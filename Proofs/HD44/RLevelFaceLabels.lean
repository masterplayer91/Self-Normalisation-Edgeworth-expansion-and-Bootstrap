import HD44.MarkLFFaceEstimate
import HD44.TrialPolySmooth
import HD44.GJetIncidence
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

/-- Number of actual scatter entries in each term, before padding. -/
def faceDegree : Term p → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

def faceLabels : ∀ i : Term p, Fin (faceDegree i) → Coord p
  | .inl u => u
  | .inr (.inl u) => u
  | .inr (.inr u) => u

theorem faceDegree_pos (i : Term p) : 1 ≤ faceDegree i := by
  rcases i with u | u | u <;> simp [faceDegree]

theorem faceDegree_le (i : Term p) : faceDegree i ≤ 3 := by
  rcases i with u | u | u <;> simp [faceDegree]

theorem pad_labels (p : ℕ) :
    MarkLF.pad (faceLabels (p := p)) = labels p := by
  funext i r
  rcases i with u | u | u <;> fin_cases r <;> rfl

/-- Maximum coefficient mass and coordinate incidence only on the observed faces. -/
def FaceBounds (n : ℕ) (f : Score p) (I : Finset (Fin p)) (ω : Weights p C) (B : ℝ) :=
  ∀ j ∈ I, (∑ i,|coefficients n f j i|) ≤ B ∧ ∀ r,
    (∑ i, |coefficients n f j i| * MarkLF.multiplicity (faceLabels i) r) ≤
      B*(ω.w r + if r = j then 1 else 0)

/-- Per-order derivative incidence, counting both slots with repetition. -/
def IncidenceBound (n : ℕ) (f : Score p) (ω : Weights p C) (B : ℝ) :=
  ∀ j r, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
    √(Dsize n p) * (∑ u : Fin k → Coord p,
      |entryD (f j) 0 k u| * MarkLF.multiplicity u r) ≤
        B*(ω.w r + if r = j then 1 else 0)

theorem face_bounds (h : CoefBound n f B) (hi : IncidenceBound n f ω B)
    (I : Finset (Fin p)) : FaceBounds n f I ω B := by
  intro j _
  refine ⟨coeff_mass h j,?_⟩
  intro r
  have h1 := hi j r 1 (by decide) (by decide)
  have h2 := hi j r 2 (by decide) (by decide)
  have h3 := hi j r 3 (by decide) (by decide)
  have bn : 0 ≤ B := (show 0 ≤ √(Dsize n p)*(∑ u : Fin 1 → Coord p,
    |entryD (f j) 0 1 u|) by positivity).trans (h j 1 (by decide) (by decide))
  have nn := mul_nonneg bn (add_nonneg (ω.nn r)
    (show 0 ≤ if r = j then (1:ℝ) else 0 by split <;> norm_num))
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [coefficients,faceLabels,faceDegree,abs_div,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),div_mul_eq_mul_div,mul_assoc,
    ←Finset.sum_div,←mul_sum]
  norm_num
  linarith

end HD44.Six.Counts.SparseRank.TrialPoly
