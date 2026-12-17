import EndpointLocalization
/-! A smooth extension of the denominator off its good set incurs an
exponentially small error even after taking the s-th row difference. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments Real Filter
open scoped Topology BigOperators

theorem difference_lipschitz {f g : ℕ → ℝ} {E : ℝ} (h : ∀ j, |f j - g j| ≤ E)
    (s i : ℕ) : |fd f s i - fd g s i| ≤ 2^s * E := by
  induction s generalizing i with
  | zero => simpa [fd] using h i
  | succ s ih =>
    rw [fd, fd, sub_sub_sub_comm]
    exact (abs_sub ..).trans ((add_le_add (ih (i+1)) (ih i)).trans_eq
      (by rw [pow_succ]; ring))

theorem decay_budget (s p : ℕ) {c : ℝ} (cp : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^s * ((p:ℝ)*exp (-c*n)) ≤ stepSize n ^ (3*s) := by
  let a := ((3*s:ℕ):ℝ)/2
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a c cp).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul ((2:ℝ)^s * p)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with n hn np
  have np' : 0 < (n:ℝ) := by exact_mod_cast np
  have eq : stepSize n ^ (3*s) = ((n:ℝ)^a)⁻¹ := by
    rw [stepSize, inv_pow, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul np'.le]
    congr 2; dsimp [a]; ring
  rw [eq, ← one_div, le_div_iff₀ (by positivity : 0 < (n:ℝ)^a)]
  change (2:ℝ)^s * p * ((n:ℝ)^a * exp (-c * n)) < 1 at hn
  exact le_trans (le_of_eq (by ring : (2:ℝ)^s * ((p:ℝ)*exp (-c*n))* (n:ℝ)^a =
    (2:ℝ)^s * p * ((n:ℝ)^a * exp (-c * n)))) hn.le

/-- The remaining mixed-block analytic estimate may be proved with a smooth,
positive d on all of ℝ. Only d(t)=√t for t≥1/2 is needed for transfer. -/
def SafeMixedEstimate (d : ℝ → ℝ) (p s : ℕ) (q M κ K b ρ : ℝ) : Prop :=
  RowsEstimate p s q M κ K b ρ (fun P A B n C =>
    ∀ i : ℕ, i+s ≤ n → |fd (safeActual d P A B n) s i| ≤ C * (stepSize n)^(3*s))

theorem mixed_of_safe {p s : ℕ} {q M κ K b ρ : ℝ} (q3 : 3 ≤ q) (m0 : 0 ≤ M)
    {d : ℝ → ℝ} (md : Measurable d) (hd : ∀ t, 1/2 ≤ t → d t = √t)
    (hc : SafeMixedEstimate d p s q M κ K b ρ) :
    MixedEstimate p s q M κ K b ρ := by
  obtain ⟨C,c0,hC⟩ := hc
  let L := 4*(1+M)
  let c := (L^2)⁻¹/4
  have lp : 0 < L := by dsimp [L]; positivity
  have cp : 0 < c := by dsimp [c]; positivity
  have grow : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := by
    simp_rw [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  refine ⟨1+C, by positivity, ?_⟩
  filter_upwards [hC, decay_budget s p cp, grow.eventually_ge_atTop L,
    eventually_gt_atTop 0] with n hn hde ht np
  intro n2 P A std mom sp fac gap B rect i hi
  have local_bd (j : ℕ) : |actual P A B n j - safeActual d P A B n j| ≤
      (p:ℝ)*exp (-c*n) :=
    (localization np md hd P A rect j).trans (bad_columns_uniform q3 m0 rfl ht P std mom j)
  have err := (difference_lipschitz local_bd s i).trans hde
  have mix := hn n2 P A std mom sp fac gap B rect i hi
  have tr := abs_sub_le (fd (actual P A B n) s i) (fd (safeActual d P A B n) s i) 0
  rw [sub_zero,sub_zero] at tr
  exact tr.trans ((add_le_add err mix).trans_eq (by ring))

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.mixed_of_safe
