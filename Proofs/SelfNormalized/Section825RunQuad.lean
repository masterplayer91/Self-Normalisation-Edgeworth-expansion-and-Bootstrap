import SelfNormalized.Section824RunResult
import SelfNormalized.Section811Quadratic
import SelfNormalized.Section811Bennett
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

theorem quad_bounded (s t : ℝ) {w : ℝ} (h : |w| ≤ 4) :
    |quadPhase s t w| ≤ 21 * max |s| |t| := by
  unfold quadPhase
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have a : |w^2-1| ≤ 17 := abs_le.mpr (by
    constructor <;> nlinarith [sq_nonneg w,(abs_le.mp h).1,(abs_le.mp h).2])
  have b := mul_le_mul (le_max_left |s| |t|) h (abs_nonneg _) ((abs_nonneg _).trans (le_max_left ..))
  have c := mul_le_mul (le_max_right |s| |t|) a (abs_nonneg _) ((abs_nonneg _).trans (le_max_right ..))
  linarith only [b,c]

theorem quad_taylor (law : runPair ν r) (small : 21 * max |s| |t| ≤ 1) :
    ‖phi (ν:Measure ℝ) (quadPhase s t) - ((1-(s^2+2*s*t+(r-1)*t^2)/2:ℝ):ℂ)‖ ≤
     2/9 * (21 * max |s| |t|)^3 := by
  let μ := (ν:Measure ℝ)
  let f := quadPhase s t
  let z := fun w => Complex.exp ((f w:ℂ) * Complex.I)
  let l := 21 * max |s| |t|
  have choice : ν = runOneLaw ∨ ν = runTwoLaw := law.elim (fun h=>.inl h.1) (fun h=>.inr h.1)
  have supp : ∀ᵐ w ∂μ, |f w| ≤ l := ((run_matching choice).2.1).mono fun w h=>quad_bounded _ _ h
  have fm : Measurable f := by unfold f quadPhase; fun_prop
  have fi : Integrable f μ := (integrable_const (μ:=μ) l).mono' fm.aestronglyMeasurable
    (supp.mono fun _ hw=>by rw [Real.norm_eq_abs]; exact hw)
  have sqi : Integrable (fun w=>f w^2) μ := by
    refine (integrable_const (μ:=μ) (l^2)).mono' (fm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [supp] with w hw
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hw _
  have zi : Integrable z μ := by
    refine (integrable_const (μ:=μ) (1:ℝ)).mono' (show Measurable z by unfold z f quadPhase;fun_prop).aestronglyMeasurable ?_
    exact ae_of_all _ fun w=>(Complex.norm_exp_ofReal_mul_I _).le
  let g := fun w=>1-f w^2/2
  have gi : Integrable g μ := (integrable_const _).sub (sqi.div_const _)
  have avg : (∫ w, ((g w:ℂ)+(f w:ℂ)*Complex.I) ∂μ) =
      ((1-(s^2+2*s*t+(r-1)*t^2)/2:ℝ):ℂ) := by
    have m1 : (∫ w, f w ∂μ) = 0 := (run_covariance law s t).1
    have m2 : (∫ w, f w^2 ∂μ) = s^2+2*s*t+(r-1)*t^2 := (run_covariance law s t).2.1
    rw [integral_add gi.ofReal (fi.ofReal.mul_const _),integral_mul_const,
      integral_complex_ofReal,integral_complex_ofReal,m1]
    unfold g
    rw [integral_sub (integrable_const _) (sqi.div_const _),integral_div,m2]
    simp
  have ji : Integrable (fun w=> (g w:ℂ)+(f w:ℂ)*Complex.I) μ:=gi.ofReal.add (fi.ofReal.mul_const _)
  change ‖(∫ w,z w ∂μ)-_‖≤_
  rw [←avg,←integral_sub zi ji]
  refine (norm_integral_le_of_norm_le_const (C:=2/9*l^3) ?_).trans ?_
  · filter_upwards [supp] with w hw
    exact (OrdinaryWildThreeHalves.Section811.cexp_I_taylor2 (hw.trans small)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw 3) (by norm_num))
  simp [l]
end SelfNormalized.TwoRunBounds
end
