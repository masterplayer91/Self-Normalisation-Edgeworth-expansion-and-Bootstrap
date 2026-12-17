import HD44.RInterOutputLayer
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

variable {i : ι} {y : (ι → ℝ) × ℝ} {J : ι → ℝ} {nn : ∀ u, 0 ≤ J u} {a c L : ℝ}

/-- A dimension-independent price for all output derivatives needed
through order four. -/
def outputPrice (C T : ℝ) := outputLayer C T 3

theorem outputPrice_nn (hc : 0 ≤ C) (ht : 1 ≤ T) : 0 ≤ outputPrice C T := by
  have tp := zero_lt_one.trans_le ht
  have sc := scalePrice_nn 3
  have inv := Frame.inv_nn (by norm_num : (0:ℝ) ≤ 2) sc 3
  unfold outputPrice outputLayer mixedPrice projectionPrice
  positivity

theorem difference_cost (loc : Location n p q T) (hJ : J i ≤ 4)
    (ha : 0 ≤ a) (au : a ≤ 34) (hr : |y.2| ≤ C*q)
    (hl : 1/2 ≤ c + a / Dsize n p * y.1 i) (hu : c + a / Dsize n p * y.1 i ≤ 2)
    (k : ℕ) (hk : k ≤ 3) :
    let d := frame q J nn
    let F := fittedDifference i c a (Dsize n p) y
    q * d.cost y (k+1) true F ≤ outputPrice C T ∧
      Dsize n p * horizontal d y k F ≤ outputPrice C T * q := by
  let d := frame q J nn
  let F := fittedDifference i c a (Dsize n p) y
  have h := output_layer_cost loc hJ nn ha au hr hl hu 3
  refine ⟨(mul_le_mul_of_nonneg_left (d.increase y (Nat.succ_le_succ hk) true F)
    loc.sp.le).trans h.1, ?_⟩
  have dp : 0 ≤ Dsize n p := zero_le_one.trans size_lb
  refine (mul_le_mul_of_nonneg_left ?_ dp).trans h.2
  exact sum_le_sum fun u _ => d.increase y hk true (along (d.axis (some u)) F)

end HD44.Six.Counts.SparseRank.TrialPoly
