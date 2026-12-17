import HD44.LowFrequencyReduction
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

open Counts.SparseRank (fitLinear)
variable {G c₀ H₁ U : ℝ} {θ s : Vec p} {l : Labels ι p} {a : Fin p → ι → ℝ}

open Counts.SparseRank (blurWidth blockExponent)
variable {σ : ℝ}

open GaussianPair (dens0 density N)
open Counts.SparseRank (kernelBlock tailKernel tailKernel_eq)

def cutDensity (σ a t : ℝ) := (Set.Ioi t).indicator (fun x => normalDensity σ (a-x))

theorem scaled_normal (sp : 0 < σ) (u : ℝ) (su : |u| = 1) (a z : ℝ) :
    σ*normalDensity σ (a-(a+u*σ*z)) = gaussianPDFReal 0 1 z := by
  rw [normalDensity,density,show (a-(a+u*σ*z))^2 = σ^2*z^2 by
    rw [show a-(a+u*σ*z) = -(u*σ*z) by ring,neg_sq,mul_pow,mul_pow,←sq_abs u,su];ring,
    show -(σ^2*z^2)/(2*σ^2) = -z^2/2 by field_simp; ring]
  field_simp

theorem normal_sub (sp : 0 < σ) (u : ℝ) (su : |u| = 1) (a : ℝ) (g : ℝ → ℝ) :
    (∫ x,g x) = ∫ z,σ*g (a+u*σ*z) := by
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x => g (a+x)) (u*σ),
    integral_add_left_eq_self,abs_inv,abs_mul,su,one_mul,abs_of_pos sp,smul_eq_mul,
    ←mul_assoc,mul_inv_cancel₀ sp.ne',one_mul]

theorem cut_probability (sp : 0 < σ) (u : ℝ) (su : |u| = 1) (a t : ℝ) :
    (∫ x,cutDensity σ a t x) = GaussianPair.N.real {z | t < a+u*σ*z} := by
  rw [normal_sub sp u su a,GaussianPair.formula,←integral_indicator
    (show MeasurableSet {z : ℝ | t < a+u*σ*z} from measurableSet_lt measurable_const (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : t < a+u*σ*z
  · simpa [cutDensity,h] using scaled_normal sp u su a z
  · simp [cutDensity,h]

theorem whole_normal (sp : 0 < σ) (a : ℝ) :
    (∫ x,normalDensity σ (a-x)) = 1 := by
  rw [normal_sub sp 1 (abs_of_pos zero_lt_one) a]
  simp_rw [scaled_normal sp 1 (abs_of_pos zero_lt_one) a]
  simpa using (GaussianPair.formula Set.univ).symm

theorem cut_int (sp : 0 < σ) (a t : ℝ) : Integrable (cutDensity σ a t) := by
  have i : Integrable (fun x => normalDensity σ (a-x)) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (whole_normal sp a))
  exact i.indicator measurableSet_Ioi

def signB (b : Bool) : ℝ := if b then 1 else -1
theorem signB_abs (b : Bool) : |signB b| = 1 := by cases b <;> simp [signB]

theorem split_tail (sp : 0 < σ) (a t d : ℝ) (pos : 0 ≤ t+d) :
    tailKernel σ a (t+d) = ∑ b : Bool, ∫ x,cutDensity σ (signB b*a-d) t x := by
  simp_rw [show ∀ b : Bool, (∫ x,cutDensity σ (signB b*a-d) t x) =
    GaussianPair.N.real {z | t < signB b*a-d+signB b*σ*z} from
      fun b => cut_probability sp _ (signB_abs b) _ _]
  let P := {z : ℝ | t < signB true*a-d+signB true*σ*z}
  let Q := {z : ℝ | t < signB false*a-d+signB false*σ*z}
  have eq : {z : ℝ | t+d < |a+σ*z|} = P ∪ Q := by
    ext z
    simp only [P,Q,Set.mem_setOf_eq,Set.mem_union,lt_abs,signB]
    norm_num
    constructor <;> rintro (h|h) <;> [left;right;left;right] <;> linarith
  have dj : Disjoint P Q := by
    rw [Set.disjoint_left]
    intro z h g
    simp [P,Q,signB] at h g
    linarith
  have mq : MeasurableSet Q := measurableSet_lt measurable_const (by fun_prop)
  rw [tailKernel_eq,eq,measureReal_union dj mq,Fintype.sum_bool]

end Cubic
end Uniform
end HD44.Six
