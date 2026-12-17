import MixR28Contract
/-! Compact approximation suffices. The data shifts stay inside a unit ball.
Unbounded Gaussian shifts are handled using a moment at order 3s. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}


theorem shift_zero (P : RowLaw p) (h : Reg 0 C F) {w : Vec p → State p}
    (mw : Measurable w) :
    Reg 0 C (fun u => ∫ x, F (u + w x) ∂(P : Measure (Vec p))) := by
  have m : Measurable (fun t : State p × Vec p => F (t.1 + w t.2)) :=
    h.meas.comp (measurable_fst.add (mw.comp measurable_snd))
  refine ⟨(m.stronglyMeasurable.integral_prod_right' (ν:=(P : Measure (Vec p)))).measurable,?_⟩
  intro u
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono (shift_integrable P h mw u).abs (integrable_const C)
    (fun x => h.bound (u+w x))).trans_eq
  simp

theorem iter_zero (P R : RowLaw p) (n k : ℕ) (h : Reg 0 C F) :
    Reg 0 (2^k*C) ((delta P R n)^[k] F) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have a := shift_zero P ih (step_data_meas p n)
    have b := shift_zero R ih (step_gauss_meas p n)
    refine ⟨a.meas.sub b.meas,fun u => ?_⟩
    exact (abs_sub ..).trans ((add_le_add (a.bound u) (b.bound u)).trans_eq (by ring))

theorem data_short (hn : 0 < n) (x : Vec p) : ‖dataStep n x‖ ≤ 1 := by
  let y := cutVec (√(n:ℝ)) x
  have hp := hstep_pos hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have sq : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt hn1
  have sm : stepSize n * size y ≤ 1 := by
    rw [stepSize,inv_mul_le_iff₀ (by positivity : 0 < √(n:ℝ)),mul_one]
    exact (cut_size x sq).1
  rw [dataStep,Prod.norm_def]
  apply max_le
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 ‖y‖) hp.le).trans sm
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hv : ‖dataV y‖ ≤ size y ^ 2 := by
      have b := dataV_bound y
      rw [vert,Prod.norm_def] at b
      exact (le_max_right ..).trans b
    apply (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hp.le (size_pos y).le) sm

theorem gauss_short (hn : 0 < n) (y : Vec p) (small : stepSize n * size y ≤ 1) :
    ‖gaussStep n y‖ ≤ 1 := by
  have hp := hstep_pos hn
  rw [gaussStep,Prod.norm_def]
  apply max_le
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 ‖y‖) hp.le).trans small
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have b : ‖fun _ : Fin p => (1:ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => norm_one.le)
    exact (mul_le_of_le_one_right (sq_nonneg _) b).trans (pow_le_one₀ hp.le (step_le_one hn))

theorem large_integral (R : RowLaw p) (m : ℕ) (mom : momentBound R (m:ℝ) Q) {h A D : ℝ}
    (hp : 0 < h) (an : 0 ≤ A) (k : Vec p → ℝ)
    (ki : Integrable k (R : Measure (Vec p)))
    (bd : ∀ y, |k y| ≤ D + A*(h * size y)^m) :
    |∫ y, k y ∂(R : Measure (Vec p))| ≤ D + A*h^m*(1+p*Q) := by
  let μ := (R : Measure (Vec p))
  let W := fun x : Vec p => 1 + ∑ i, |x i|^(m:ℝ)
  have gd : Integrable W μ :=
    (integrable_const _).add (integrable_finset_sum _ fun i _ => (mom i).1)
  have mg : (∫ x, W x ∂μ) ≤ 1+p*Q := by
    dsimp [W]
    rw [integral_add (integrable_const _) (integrable_finset_sum _ fun j _ => (mom j).1),
      integral_const, integral_finset_sum _ (fun j _ => (mom j).1)]
    simp only [measureReal_univ_eq_one, smul_eq_mul, one_mul]
    exact add_le_add_left ((sum_le_sum (fun j _ => (mom j).2)).trans_eq (by simp)) _
  have e (y : Vec p) : |k y| ≤ D + A*h^m*W y := by
    apply (bd y).trans
    rw [mul_pow,← mul_assoc]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← rpow_natCast]
    exact size_power y (Nat.cast_nonneg _)
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono ki.abs ((integrable_const D).add (gd.const_mul (A*h^m))) e).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (gd.const_mul _),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left mg (by positivity))

theorem translate_error (P R : RowLaw p) {G : State p → ℝ} {D : ℝ} (hn : 0 < n)
    (m : ℕ) (mom : momentBound R (m:ℝ) Q)
    (f : Reg 0 C F) (g : Reg 0 C G) (dn : 0 ≤ D) (u : State p)
    (near : ∀ v, ‖v‖ ≤ 1 → |F (u+v) - G (u+v)| ≤ D) :
    |delta P R n F u - delta P R n G u| ≤
      2*D + (2*C)*stepSize n^m*(1+p*Q) := by
  let a := fun x => F (u + dataStep n x) - G (u + dataStep n x)
  let b := fun x => F (u + gaussStep n x) - G (u + gaussStep n x)
  have ai : Integrable a (P : Measure (Vec p)) :=
    (shift_integrable P f (step_data_meas _ _) _).sub (shift_integrable P g (step_data_meas _ _) _)
  have bi : Integrable b (R : Measure (Vec p)) :=
    (shift_integrable R f (step_gauss_meas _ _) _).sub (shift_integrable R g (step_gauss_meas _ _) _)
  have ma : |∫ x, a x ∂(P : Measure (Vec p))| ≤ D := by
    apply abs_integral_le_integral_abs.trans
    exact (integral_mono ai.abs (integrable_const D) (fun x => near _ (data_short hn x))).trans_eq (by simp)
  have hp := hstep_pos hn
  have cp := f.nonneg
  have mb : |∫ x, b x ∂(R : Measure (Vec p))| ≤ D+(2*C)*stepSize n^m*(1+p*Q) := by
    apply large_integral R m mom hp (by positivity) b bi
    intro y
    have sy := size_pos y
    rcases le_total (stepSize n*size y) 1 with small|large
    · exact (near _ (gauss_short hn y small)).trans (le_add_of_nonneg_right (by positivity))
    apply (abs_sub ..).trans
    apply (add_le_add (f.bound _) (g.bound _)).trans
    rw [← two_mul]
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ large)).trans (le_add_of_nonneg_left dn)
  unfold delta
  rw [sub_sub_sub_comm,
    ← integral_sub (shift_integrable P f (step_data_meas _ _) _) (shift_integrable P g (step_data_meas _ _) _),
    ← integral_sub (shift_integrable R f (step_gauss_meas _ _) _) (shift_integrable R g (step_gauss_meas _ _) _)]
  exact (abs_sub ..).trans ((add_le_add ma mb).trans_eq (by ring))

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.translate_error
