import SelfNormalized.Section826WeightCompact
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.Pi
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open scoped ContDiff
variable {ι : Type*} [Fintype ι]

def segmentWave (s x : ℝ) : ℂ := Complex.exp (-(↑(s*x) * Complex.I))

def segmentProfile (s r : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..r, segmentWave s x + segmentWave (-s) x

theorem segmentWave_norm (s x : ℝ) : ‖segmentWave s x‖ = 1 := by
  rw [segmentWave, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem segmentWave_deriv (s x : ℝ) :
    HasDerivAt (segmentWave s) (segmentWave s x * (-(s:ℂ)*Complex.I)) x := by
  have h := ((((hasDerivAt_id' x).const_mul s).ofReal_comp.mul_const Complex.I).neg).cexp
  unfold segmentWave
  simpa using h

theorem segmentProfile_continuous :
    Continuous (fun z : ℝ × ℝ => segmentProfile z.1 z.2) := by
  unfold segmentProfile segmentWave
  fun_prop

theorem segmentProfile_deriv (s r : ℝ) :
    HasDerivAt (segmentProfile s) (segmentWave s r + segmentWave (-s) r) r := by
  have h : Continuous (fun x => segmentWave s x + segmentWave (-s) x) := by
    unfold segmentWave
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 r)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem segmentProfile_smooth (s : ℝ) : ContDiff ℝ ∞ (segmentProfile s) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun r => (segmentProfile_deriv s r).differentiableAt, ?_⟩
  rw [show deriv (segmentProfile s) = fun r => segmentWave s r + segmentWave (-s) r from
    funext fun r => (segmentProfile_deriv s r).deriv]
  have sm (u : ℝ) : ContDiff ℝ ∞ (segmentWave u) := by
    have m : ContDiff ℝ ∞ (fun r : ℝ => u*r) := contDiff_const.mul contDiff_id
    exact (((Complex.ofRealCLM.contDiff.comp m).mul contDiff_const).neg).cexp
  exact (sm _).add (sm _)

theorem segmentProfile_iterated (s : ℝ) (j : ℕ) :
    iteratedDeriv (j+1) (segmentProfile s) = fun r =>
      segmentWave s r * (-(s:ℂ)*Complex.I)^j +
      segmentWave (-s) r * (-((-s:ℝ):ℂ)*Complex.I)^j := by
  induction j with
  | zero =>
    ext r : 1
    simpa using (segmentProfile_deriv s r).deriv
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext r
    have h := ((segmentWave_deriv s r).mul_const ((-(s:ℂ)*Complex.I)^j)).add
      ((segmentWave_deriv (-s) r).mul_const ((-((-s:ℝ):ℂ)*Complex.I)^j))
    rw [h.deriv]
    ring

theorem segmentProfile_bound (s r : ℝ) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (segmentProfile s) r‖ ≤ (2 * (1+|r|)) * (1+|s|)^j := by
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one]
    have e (x : ℝ) : ‖segmentWave s x + segmentWave (-s) x‖ ≤ 2 := by
      simpa [segmentWave_norm,one_add_one_eq_two] using norm_add_le (segmentWave s x) (segmentWave (-s) x)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => e x)).trans ?_
    rw [sub_zero]
    linarith
  | succ j =>
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, segmentProfile_iterated]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, segmentWave_norm, norm_pow, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, one_mul, mul_one]
    rw [← two_mul]
    exact mul_le_mul (by linarith [abs_nonneg r]) ((pow_le_pow_left₀ (abs_nonneg s)
      (le_add_of_nonneg_left zero_le_one) j).trans
      (pow_le_pow_right₀ (by simp) (Nat.le_succ _))) (by positivity) (by positivity)

theorem segmentProfile_eq (s r : ℝ) (hr : 0 ≤ r) :
    segmentProfile s r = ∫ x in Icc (-r) r, segmentWave s x := by
  have h (t : ℝ) : Continuous (segmentWave t) := by unfold segmentWave; fun_prop
  have e : segmentWave (-s) = fun x => segmentWave s (-x) := by
    ext x : 1
    simp [segmentWave]
  rw [segmentProfile, intervalIntegral.integral_add ((h s).intervalIntegrable _ _)
    ((h (-s)).intervalIntegrable _ _), e, intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals ((h s).intervalIntegrable _ _)
      ((h s).intervalIntegrable _ _), intervalIntegral.integral_of_le (neg_le_self hr),
    integral_Icc_eq_integral_Ioc]

theorem moving_integral_factor (s w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∫ u in Icc (-w) w, Complex.exp (-(↑(∑ i, s i * u i) * Complex.I))) =
      ∏ i, segmentProfile (s i) (w i) := by
  classical
  let g := fun i => (Icc (-w i) (w i)).indicator (segmentWave (s i))
  rw [← integral_indicator measurableSet_Icc]
  refine Eq.trans ?_ ((integral_fintype_prod_eq_prod ι g).trans ?_)
  · apply integral_congr_ae
    filter_upwards with u
    by_cases h : u ∈ Icc (-w) w
    · rw [indicator_of_mem h, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
        Complex.exp_sum]
      exact Finset.prod_congr rfl fun i _ =>
        (indicator_of_mem (show u i ∈ Icc (-w i) (w i) from ⟨h.1 i,h.2 i⟩) (segmentWave (s i))).symm
    rw [indicator_of_not_mem h]
    have ex : ∃ i, u i ∉ Icc (-w i) (w i) := by
      by_contra no
      have nh (i) : u i ∈ Icc (-w i) (w i) := by
        by_contra hn
        exact no ⟨i, hn⟩
      exact h ⟨fun i => (nh i).1, fun i => (nh i).2⟩
    obtain ⟨i,hi⟩ := ex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem hi _)).symm
  apply Finset.prod_congr rfl
  intro i _
  rw [segmentProfile_eq _ _ (hw i)]
  exact integral_indicator measurableSet_Icc

#print axioms moving_integral_factor
#print axioms segmentProfile_bound

end SelfNormalized.TwoRunBounds
end
