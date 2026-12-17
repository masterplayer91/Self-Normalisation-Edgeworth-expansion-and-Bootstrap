import HD44.BandVolume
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

theorem extend_meas (I : Finset (Fin p)) (j : Fin p) :
    Measurable (fun v => extendI I v j) := by
  by_cases h : j ∈ I
  · simp only [extendI,dif_pos h]
    exact measurable_pi_apply _
  · simp only [extendI,dif_neg h]
    exact measurable_const

theorem band_meas (n : ℕ) (I : Finset (Fin p)) (c₀ H₁ : ℝ) :
    MeasurableSet (band n I c₀ H₁) := by
  have m : Measurable (len I) := (Finset.measurable_sum _
    (fun j _ => (extend_meas I j).pow_const 2)).sqrt
  exact (measurableSet_le measurable_const m).inter
    (measurableSet_le ((m.mul_const _).mul_const _) measurable_const)

def blockTransform (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ : Vec p) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (v : I → ℝ) :=
  ∫ w in chart Y l 51, Complex.exp (pair
    (∑ j,θ j * faceScore Y l a s w j)
    (∑ j,extendI I v j * faceScore Y l a s w j)) ∂sample ν n

theorem transform_meas (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ : Vec p) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) :
    Measurable (blockTransform Y l a s θ ν I) := by
  have m (j : Fin p) : Measurable (fun w => faceScore Y l a s w j) := by
    have mf := Counts.SparseRank.fit_meas Y j
    have mr := realized_meas Y l
    unfold faceScore poly
    fun_prop
  let F := fun x : (I → ℝ) × Vec n => Complex.exp (pair
    (∑ j,θ j * faceScore Y l a s x.2 j)
    (∑ j,extendI I x.1 j * faceScore Y l a s x.2 j))
  have mf : Measurable F := by
    have e (j : Fin p) := extend_meas I j
    unfold F pair
    fun_prop
  exact (mf.stronglyMeasurable.integral_prod_right'
    (ν:=(sample ν n).restrict (chart Y l 51))).measurable

theorem radial (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ : Vec p) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p))
    (v : I → ℝ) (vp : 0 < len I v) :
    ∃ d, On d I ∧ ∑ j,d j^2 = 1 ∧
      blockTransform Y l a s θ ν I v = faceWave Y l a s θ d (len I v) ν := by
  let d := fun j => extendI I v j / len I v
  refine ⟨d,?_,?_,?_⟩
  · intro j hj
    simp [d,extendI,hj]
  · simp only [d,div_pow,←Finset.sum_div]
    have h : (len I v)^2 = ∑ j,extendI I v j^2 := Real.sq_sqrt (by positivity)
    rw [←h,div_self (by positivity)]
  · unfold blockTransform faceWave
    apply integral_congr_ae
    filter_upwards with w
    rw [Finset.mul_sum]
    simp only [d,←mul_assoc,mul_div_cancel₀ _ vp.ne']

end Cubic
end Uniform
end HD44.Six
