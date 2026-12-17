import HD44.RLevelFaceCenter
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

def blockCharge (D : Rows n p) (q t H : ℝ) (J : Fin p → ℝ) (I : Finset (Fin p)) :=
  (1 + ∑ i ∈ I,J i) * (H^I.card * |diagonal n D q t I|)

def pulse (r : Fin p) (a : ℝ) (i : Fin p) := if i = r then a else 0

/-- Uniform per-coordinate charges for all active minors, with a single mark. -/
def BlockSum (D : Rows n p) (q t H : ℝ) (wt : Weights p A) (C : ℝ) :=
  ∀ r : Fin p, ∀ a : ℝ, 0 ≤ a → a * wt.w r ≤ 1 →
    (∑ l ∈ range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard l,
      blockCharge D q t H (pulse r a) I) ≤ C

/-- Segment inputs involve the ordinary marked fourth derivative price. -/
def SegmentBlocks (Y D : Rows n p) (x₀ : Arr p) (q t H : ℝ) :=
  ∀ r : Fin p, ∀ a : ℝ, ∀ ha : 0 ≤ a, ∀ I : Finset (Fin p), I.card ≤ order n p →
    let d := frame q (marking covar r a) (marking_nn covar r ha)
    d.cost (0,cut n D q t) 4 true (block Y x₀ I) ≤ blockCharge D q t H (pulse r a) I

/-- At the center only, require the horizontal improvement for up to three edges. -/
def CenterBlocks (Y D : Rows n p) (q t H : ℝ) :=
  ∀ r : Fin p, ∀ a : ℝ, ∀ ha : 0 ≤ a, ∀ I : Finset (Fin p), I.card ≤ order n p →
    let d := frame q (marking covar r a) (marking_nn covar r ha)
    Dsize n p * markedHorizontal d (0,cut n D q t) 2 (block Y 0 I) ≤
      blockCharge D q t H (pulse r a) I * q^2

end HD44.Six.Counts.SparseRank.TrialPoly
