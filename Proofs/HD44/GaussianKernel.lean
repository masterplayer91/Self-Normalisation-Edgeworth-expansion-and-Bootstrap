import HD44.GaussianBracket
import HD44.Window
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {σ h : ℝ}
open Correction

/-- An iterated Fourier integral in standardized noise units. The inner
frequency integral is evaluated first, so no absolute double integral is used. -/
def tailKernel (σ x t : ℝ) : ℝ :=
  ∫ z in {z : ℝ | t < |x+σ*z|},
    dens0 * (∫ v : ℝ, Window.wave (z*v) ∂GaussianPair.N).re

theorem tailKernel_eq (σ x t : ℝ) :
    tailKernel σ x t = GaussianPair.N.real {z : ℝ | t < |x+σ*z|} := by
  let E := {z : ℝ | t < |x+σ*z|}
  have me : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  change _ = GaussianPair.N.real E
  rw [← integral_indicator_one me,GaussianPair.N,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  unfold tailKernel
  rw [←integral_indicator me]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ E
  · simp only [Set.indicator_of_mem hz, Pi.one_apply,Window.wave_normal,Complex.ofReal_re,
      smul_eq_mul,GaussianPair.density,mul_one]
  · simp [hz]

def kernelBlock (μ : Measure Ω) (X G : Fin p → Ω → ℝ) (I : Finset (Fin p))
    (chart : Set Ω) (σ r : ℝ) :=
  ∫ x in chart, ∏ j ∈ I,tailKernel σ (X j x) (G j x + r) ∂μ

theorem kernel_slice (X G : Fin p → Ω → ℝ) (I : Finset (Fin p))
    (chart : Set Ω) (σ r : ℝ) (x : Ω) :
    {z | (x,z) ∈ smoothHit X G I chart σ r} =
      if x ∈ chart then Set.pi Set.univ (fun j =>
        if j ∈ I then {z : ℝ | G j x + r < |X j x + σ*z|} else Set.univ)
      else ∅ := by
  ext z
  by_cases hx : x ∈ chart
  · simp only [smoothHit,Set.mem_setOf_eq,hx,true_and,if_true,Set.mem_pi]
    constructor
    · intro h j _
      by_cases hj : j ∈ I
      · rw [if_pos hj]; exact h j hj
      · rw [if_neg hj]; exact Set.mem_univ _
    · intro h j hj
      simpa [hj] using h j (Set.mem_univ j)
  · simp [smoothHit,hx]

theorem kernel_exact {X G : Fin p → Ω → ℝ}
    {chart : Set Ω} (mc : MeasurableSet chart) (mx : ∀ j, Measurable (X j))
    (mg : ∀ j, Measurable (G j)) (I : Finset (Fin p)) (σ r : ℝ) :
    blurred μ X G I chart σ r = kernelBlock μ X G I chart σ r := by
  have me : MeasurableSet (smoothHit X G I chart σ r) := by
    unfold smoothHit
    rw [Set.setOf_and]
    refine (mc.preimage measurable_fst).inter ?_
    simp_rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro hj
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  have m : Integrable ((smoothHit X G I chart σ r).indicator (1 : Ω × Vec p → ℝ))
      (μ.prod (freq p)) := (integrable_const (1:ℝ)).indicator me
  unfold blurred kernelBlock
  rw [←integral_indicator_one me,integral_prod _ m, ←integral_indicator mc]
  apply integral_congr_ae
  filter_upwards with x
  have ms := me.preimage (measurable_const.prodMk (measurable_id (α:=Vec p)) :
    Measurable fun z : Vec p => (x,z))
  change (∫ z, (Prod.mk x ⁻¹' smoothHit X G I chart σ r).indicator
    (1 : Vec p → ℝ) z ∂freq p) = _
  rw [integral_indicator_one ms]
  change (freq p).real {z | (x,z) ∈ smoothHit X G I chart σ r} = _
  rw [kernel_slice]
  by_cases h : x ∈ chart
  · rw [if_pos h, Set.indicator_of_mem h,Measure.real, freq,stdPi,Measure.pi_pi,
      ENNReal.toReal_prod]
    simp_rw [tailKernel_eq,apply_ite (fun E => (gaussianReal 0 1) E),measure_univ,
      apply_ite ENNReal.toReal, ENNReal.toReal_one]
    rw [←prod_filter]
    simp [GaussianPair.N,Measure.real]
  · simp [h]
end SparseRank
end Counts
end HD44.Six
