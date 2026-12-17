import EndpointComparison

/-! Restoring the original row coefficients after truncation.
All function bounds in the Taylor hypothesis are deterministic. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments EndpointVariance OperatorCylinder MeasureTheory Real Finset
open scoped BigOperators

def size {p : ℕ} (x : Vec p) : ℝ := max 1 ‖x‖

theorem size_pos {p : ℕ} (x : Vec p) : 0 < size x := lt_of_lt_of_le zero_lt_one (le_max_left ..)

theorem size_power {p : ℕ} (x : Vec p) {q : ℝ} (_q0 : 0 ≤ q) :
    size x ^ q ≤ 1 + ∑ j, |x j| ^ q := by
  have nn (j : Fin p) : 0 ≤ |x j|^q := rpow_nonneg (abs_nonneg _) _
  by_cases h : ‖x‖ ≤ 1
  · rw [size, max_eq_left h, one_rpow]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => nn j)
  have np : 0 < ‖x‖ := by linarith
  obtain ⟨j,eq⟩ : ∃ j, ‖x j‖ = ‖x‖ := by
    by_contra! bad
    exact (lt_irrefl _) ((pi_norm_lt_iff np).mpr fun i =>
      lt_of_le_of_ne (norm_le_pi_norm x i) (bad i))
  rw [size, max_eq_right (le_of_not_ge h), ← eq, Real.norm_eq_abs]
  exact (single_le_sum (f:=fun j => |x j|^q) (fun j _ => nn j)
    (mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)

theorem cut_size {p : ℕ} (x : Vec p) {τ : ℝ} (ht : 1 ≤ τ) :
    size (cutVec τ x) ≤ τ ∧ size (cutVec τ x) ≤ size x ∧
    (cutVec τ x ≠ x → τ ≤ size x) := by
  have tt : 0 ≤ τ := by linarith
  have b (j : Fin p) : |cutVec τ x j| ≤ τ ∧ |cutVec τ x j| ≤ |x j| := by
    unfold cutVec truncate
    split_ifs with h
    · exact ⟨h,le_rfl⟩
    · rw [abs_zero]; exact ⟨tt,abs_nonneg _⟩
  refine ⟨max_le ht ((pi_norm_le_iff_of_nonneg tt).mpr (fun j => (b j).1)),?_,?_⟩
  · apply max_le_max le_rfl
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      (b j).2.trans (norm_le_pi_norm x j)
  · intro ne
    by_contra! h
    apply ne
    funext j
    exact if_pos (((norm_le_pi_norm x j).trans (le_max_right 1 ‖x‖)).trans h.le)

/-- A pointwise bound on the combined error from truncating a d-th order
remainder and restoring all lower degrees. This includes q=d. -/
theorem restore_pointwise {n p d : ℕ} {q K : ℝ} (hn : 0 < n) (q0 : 0 ≤ q)
    (lo : (d:ℝ)-1 ≤ q) (hi : q ≤ d) (kn : 0 ≤ K)
    (F : Vec p → ℝ) (c : ℕ → Vec p → ℝ)
    (coeff : ∀ r < d, ∀ x, |c r x| ≤ K * size x ^ r)
    (taylor : ∀ x, ‖x‖ ≤ √(n:ℝ) →
      |F x - ∑ r ∈ range d, (stepSize n)^r*c r x| ≤ K*(stepSize n*size x)^d)
    (x : Vec p) :
    |F (cutVec (√(n:ℝ)) x) - ∑ r ∈ range d, (stepSize n)^r*c r x| ≤
      ((1+2*(d:ℝ))*K*(stepSize n)^q) * (1 + ∑ j, |x j|^q) := by
  let τ := √(n:ℝ)
  let h := stepSize n
  let y := cutVec τ x
  let B := K*(h*size x)^q
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have t1 : 1 ≤ τ := by simpa [τ] using sqrt_le_sqrt (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have hp : 0 < h := by dsimp [h, stepSize]; positivity
  have tp : 0 < τ := by linarith
  have eq : h*τ = 1 := inv_mul_cancel₀ tp.ne'
  have sy : 0 < size y := size_pos _
  have sx : 0 < size x := size_pos _
  have bn : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨yt,yx,xx⟩ := cut_size x t1
  have le : h * size y ≤ 1 := (mul_le_mul_of_nonneg_left yt hp.le).trans_eq eq
  have tail : |F y - ∑ r ∈ range d, h^r*c r y| ≤ B := by
    apply (taylor y ((le_max_right _ _).trans yt)).trans
    apply mul_le_mul_of_nonneg_left _ kn
    rw [← rpow_natCast]
    exact (rpow_le_rpow_of_exponent_ge (by positivity) le hi).trans
      (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left yx hp.le) q0)
  have restore (r : ℕ) (hr : r ∈ range d) : |h^r*c r y - h^r*c r x| ≤ 2*B := by
    by_cases same : y = x
    · rw [same, sub_self, abs_zero]; positivity
    have hx : 1 ≤ h*size x := eq.symm.le.trans (mul_le_mul_of_nonneg_left (xx same) hp.le)
    have rd := mem_range.mp hr
    have rq : (r:ℝ) ≤ q := by
      have e : (r:ℝ)+1 ≤ d := by exact_mod_cast (show r+1 ≤ d by omega)
      linarith
    have bd (z : Vec p) (hz : size z ≤ size x) : |h^r*c r z| ≤ B := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^r)]
      apply (mul_le_mul_of_nonneg_left (coeff r rd z) (pow_nonneg hp.le r)).trans
      rw [mul_left_comm, ← mul_pow, ← rpow_natCast]
      apply mul_le_mul_of_nonneg_left _ kn
      have sz := size_pos z
      exact (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hz hp.le)
        (Nat.cast_nonneg _)).trans (rpow_le_rpow_of_exponent_le hx rq)
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (bd y yx) (bd x le_rfl))
  have est : |(∑ r ∈ range d, h^r*c r y) - ∑ r ∈ range d, h^r*c r x| ≤ (d:ℝ)*(2*B) := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum restore).trans_eq (by simp)
  apply (abs_sub_le _ (∑ r ∈ range d, h^r*c r y) _).trans
  apply (add_le_add tail est).trans
  calc
    _ = ((1+2*(d:ℝ))*K*h^q) * (size x)^q := by
      dsimp [B]; rw [mul_rpow hp.le sx.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (size_power x q0) (by positivity)

/-- A deterministic order-d Taylor estimate on the clipped cube costs
O(h^q) after integration under just the original marginal q-th moments. -/
theorem restore_row {n p d : ℕ} {q K M : ℝ} (hn : 0 < n) (q0 : 0 ≤ q)
    (lo : (d:ℝ)-1 ≤ q) (hi : q ≤ d) (kn : 0 ≤ K)
    (P : RowLaw p) (mom : momentBound P q M)
    (F : Vec p → ℝ) (c : ℕ → Vec p → ℝ)
    (fm : Measurable F) (cm : ∀ r, Measurable (c r))
    (coeff : ∀ r < d, ∀ x, |c r x| ≤ K * size x ^ r)
    (taylor : ∀ x, ‖x‖ ≤ √(n:ℝ) →
      |F x - ∑ r ∈ range d, (stepSize n)^r*c r x| ≤ K*(stepSize n*size x)^d) :
    let R := fun x => F (cutVec (√(n:ℝ)) x) - ∑ r ∈ range d, (stepSize n)^r*c r x
    Integrable R (P : Measure (Vec p)) ∧
    |∫ x, R x ∂(P : Measure (Vec p))| ≤ (1+2*(d:ℝ))*K*(stepSize n)^q*(1+p*M) := by
  intro R
  let μ := (P : Measure (Vec p))
  let D := (1+2*(d:ℝ))*K*(stepSize n)^q
  let g := fun x : Vec p => 1 + ∑ j, |x j|^q
  have gd : Integrable g μ :=
    (integrable_const _).add (integrable_finset_sum _ fun j _ => (mom j).1)
  have D0 : 0 ≤ D := by dsimp [D, stepSize]; positivity
  have mg : (∫ x, g x ∂μ) ≤ 1+p*M := by
    dsimp [g]
    rw [integral_add (integrable_const _) (integrable_finset_sum _ fun j _ => (mom j).1),
      integral_const, integral_finset_sum _ (fun j _ => (mom j).1)]
    simp only [measureReal_univ_eq_one, smul_eq_mul, one_mul]
    exact add_le_add_left ((sum_le_sum (fun j _ => (mom j).2)).trans_eq (by simp)) _
  have cutm : Measurable (cutVec (p:=p) (√(n:ℝ))) := by
    apply measurable_pi_lambda; intro i
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp (measurable_pi_apply i)
  have rm : Measurable R := by
    apply (fm.comp cutm).sub
    exact Finset.measurable_sum _ (fun r _ => measurable_const.mul (cm r))
  have point (x : Vec p) : |R x| ≤ D*g x :=
    restore_pointwise hn q0 lo hi kn F c coeff taylor x
  have ri : Integrable R μ := (gd.const_mul D).mono' rm.aestronglyMeasurable (ae_of_all _ point)
  refine ⟨ri, abs_integral_le_integral_abs.trans ?_⟩
  have u := integral_mono ri.abs (gd.const_mul D) point
  rw [integral_const_mul] at u
  exact u.trans (mul_le_mul_of_nonneg_left mg D0)
end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.restore_row
