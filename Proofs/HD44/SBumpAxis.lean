import HD44.SBumpNorm
import HD44.SCommon
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet
open HD44.Six.Counts.SparseRank.TrialPoly (basisVec covar)
open TrialPoly.SBump
open TrialPoly (levelFloor level_pos location_lower)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p]
variable {q T r c : ℝ} {P : RowLaw p} {D : Rows p p} {x₀ : Slot p → ℝ}

namespace Bump


abbrev InputSpace (p : ℕ) := Full p

def Limited (n : ℕ) (q : ℝ) (a : InputSpace p) :=
  (∀ l, |a.1.1 l| ≤ 1) ∧
  (∀ i, |a.1.2.1 i| ≤ √(n:ℝ)/q*2 ∧ |a.1.2.2 i| ≤ √(n:ℝ)/q*2) ∧
  |a.2| ≤ 1/q

def probe (p : ℕ) : InputSpace p →L[ℝ] Params p :=
  (ContinuousLinearMap.snd ℝ (Slot p → ℝ) (Params p)).comp
    (ContinuousLinearMap.fst ℝ ((Slot p → ℝ) × Params p) ℝ)

def row (D : Rows p p) (i : Fin p) (left : Bool) : InputSpace p →L[ℝ] ℝ :=
  let c : Vec p →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let pick := if left then ContinuousLinearMap.fst ℝ (Vec p) (Vec p)
    else ContinuousLinearMap.snd ℝ (Vec p) (Vec p)
  (columnNorm D i)⁻¹ • c.comp (pick.comp (probe p))

lemma row_left (D : Rows p p) (i : Fin p) (u : InputSpace p) :
    row D i true u = u.1.2.1 i / columnNorm D i := by
  rw [div_eq_inv_mul]; rfl

lemma row_right (D : Rows p p) (i : Fin p) (u : InputSpace p) :
    row D i false u = u.1.2.2 i / columnNorm D i := by
  rw [div_eq_inv_mul]; rfl

lemma row_zero (D : Rows p p) (i : Fin p) (left : Bool) (x : Slot p → ℝ) (r : ℝ) :
    row D i left ((x,0),r) = 0 := by
  cases left <;> simp [row_left,row_right]

lemma row_small (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (qp : 0 < q) (i : Fin p) (left : Bool) :
    ∀ a, Limited n q a → |row D i left a| ≤ 4/q := by
  intro a ha
  cases left
  · rw [row_right]; exact row_bound nl qp i (ha.2.1 i).2
  · rw [row_left]; exact row_bound nl qp i (ha.2.1 i).1

def ratio (p : ℕ) (r : ℝ) : InputSpace p →L[ℝ] ℝ :=
  r⁻¹ • ContinuousLinearMap.snd ℝ ((Slot p → ℝ) × Params p) ℝ

lemma ratio_one (x : Slot p → ℝ) (rp : 0 < r) : ratio p r ((x,0),r) = 1 :=
  inv_mul_cancel₀ rp.ne'

lemma ratio_price (n : ℕ) (x : Slot p → ℝ) (qp : 0 < q) (qr : q ≤ r) :
    Priced (Limited n q) ((x,0),r) q 1 ⇑(ratio p r) := by
  have rp := qp.trans_le qr
  refine ⟨zero_le_one,(ratio p r).contDiff.contDiffAt,by rw [ratio_one x rp,abs_one],?_⟩
  intro ws ne good _
  apply Level.linear (ratio p r) (by positivity) ne good
  intro a ha
  change |r⁻¹ * a.2| ≤ 1/q^2
  rw [abs_mul,abs_of_pos (by positivity : 0 < r⁻¹),← one_div]
  exact (mul_le_mul (one_div_le_one_div_of_le qp qr) ha.2.2
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Bump

end HD44.Six.Osc.Cubic.Observed.Canon
