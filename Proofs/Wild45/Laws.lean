import Wild45.WeightCalculus
import Wild45.Coefficients
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open SelfNormalized.WildWeights

def betaD (z : ℝ) := ENNReal.ofReal (betaKernel (1/2) (3/2) z / betaMass (1/2) (3/2))
def U : Measure ℝ := (volume.restrict (Set.Ioc (0:ℝ) 1)).withDensity betaD
def run1 : Measure ℝ := U.map (fun z => 4*z - 1)

def run2 : Measure ℝ :=
  let l := Real.sqrt 6
  ENNReal.ofReal ((l+2)/(2*l^2)) • volume.restrict (Set.Ioc (1-l) 1) +
  ENNReal.ofReal ((l-2)/(2*l^2)) • volume.restrict (Set.Ioc 1 (1+l))

theorem betaMass_pos : 0 < betaMass (1/2) (3/2) := by
  rw [betaMass_gamma (by norm_num) (by norm_num)]
  exact div_pos (mul_pos (Gamma_pos_of_pos (by norm_num))
    (Gamma_pos_of_pos (by norm_num))) (Gamma_pos_of_pos (by norm_num))

theorem betaD_meas : Measurable betaD := by unfold betaD betaKernel;fun_prop

theorem actual1 (f : ℝ → ℝ) (fm : Measurable f) :
    (∫ w, f w ∂run1) = runOneExpectation f := by
  unfold run1 U runOneExpectation
  rw [integral_map (by fun_prop : Measurable (fun z:ℝ => 4*z-1)).aemeasurable
      fm.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul betaD_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with z hz
  have pos : 0 ≤ betaKernel (1/2) (3/2) z :=
    mul_nonneg (Real.rpow_nonneg hz.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _)
  rw [betaD,ENNReal.toReal_ofReal (div_nonneg pos betaMass_pos.le),smul_eq_mul]
  ring

theorem actual2 (f : ℝ → ℝ) (fc : Continuous f) :
    (∫ w, f w ∂run2) = runTwoExpectation f := by
  let l := Real.sqrt 6
  have lp : 0 < l := by unfold l; positivity
  have t : 2 < l := by unfold l; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hp : 0 ≤ (l+2)/(2*l^2) := by positivity
  have hm : 0 ≤ (l-2)/(2*l^2) := div_nonneg (by linarith) (by positivity)
  have h₁ := (fc.integrableOn_Icc (μ:=volume) (a:=1-l) (b:=1)).mono_set Set.Ioc_subset_Icc_self
  have h₂ := (fc.integrableOn_Icc (μ:=volume) (a:=1) (b:=1+l)).mono_set Set.Ioc_subset_Icc_self
  unfold run2 runTwoExpectation
  dsimp only
  rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
      (h₂.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      intervalIntegral.integral_of_le (show 1-l ≤ 1 by linarith),
      intervalIntegral.integral_of_le (show 1 ≤ 1+l by linarith),
      ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hm,smul_eq_mul,smul_eq_mul]

theorem probUnit {μ : Measure ℝ} (e : (∫ _ : ℝ, (1:ℝ) ∂μ) = 1) : IsProbabilityMeasure μ := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa [integral_const,Measure.real] using e

instance p1 : IsProbabilityMeasure run1 :=
  probUnit ((actual1 _ measurable_const).trans runOneMoments.1)
instance p2 : IsProbabilityMeasure run2 :=
  probUnit ((actual2 _ continuous_const).trans runTwoMoments.1)

def W₁ : ProbabilityMeasure ℝ := ⟨run1,p1⟩
def W₂ : ProbabilityMeasure ℝ := ⟨run2,p2⟩
def twoRun : Rule := .twoRun W₁ W₂

theorem actual_moments : MomentData twoRun := by
  obtain ⟨_,_,_,_,f,g⟩ := runOneMoments
  obtain ⟨_,_,_,_,p,q⟩ := runTwoMoments
  exact ⟨(actual1 (fun z => z^4) (by fun_prop)).trans f,
         (actual2 (fun z => z^4) (by fun_prop)).trans p,
         (actual1 (fun z => z^6) (by fun_prop)).trans g,
         (actual2 (fun z => z^6) (by fun_prop)).trans q⟩

end Wild45
