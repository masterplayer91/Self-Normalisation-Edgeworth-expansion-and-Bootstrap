import HD44.RDensityEnergy
import HD44.RDensitySolveMap
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

/-- A continuous choice of signed spatial tilt. Outside the regime where
the principal equation has a bounded linear solution the zero map is used. -/
def canonicalTilt (Y : Rows n p) (I : Finset (Fin p)) (s : Vec p) (κ : ℝ) :
    (I → ℝ) →L[ℝ] Vec p :=
  if h : ∃ L : (I → ℝ) →L[ℝ] Vec p, ∀ x : I → ℝ, On (L x) I ∧
      Through Y I s (L x) (extendI I x) ∧
      ∑ j, (L x j)^2 ≤ (2/κ)^2 * ∑ j : I, x j^2 then h.choose else 0

theorem canonicalTilt_spec (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : Mill.closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (hs : ∀ i ∈ I, |s i| = 1) (x : I → ℝ) :
    On (canonicalTilt Y I s κ x) I ∧
    Through Y I s (canonicalTilt Y I s κ x) (extendI I x) ∧
    ∑ j,(canonicalTilt Y I s κ x j)^2 ≤ (2/κ)^2 * ∑ j : I,x j^2 := by
  have h : ∃ L : (I → ℝ) →L[ℝ] Vec p, ∀ x : I → ℝ, On (L x) I ∧
      Through Y I s (L x) (extendI I x) ∧
      ∑ j, (L x j)^2 ≤ (2/κ)^2 * ∑ j : I, x j^2 := solve_fit_map mn kp law r cl io hs
  rw [canonicalTilt,dif_pos h]
  exact h.choose_spec x

theorem canonicalTilt_unique (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : Mill.closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (hs : ∀ i ∈ I, |s i| = 1) (hon : On θ I) (th : Through Y I s θ (extendI I x)) :
    θ = canonicalTilt Y I s κ x := by
  obtain ⟨hc,tc,_⟩ := canonicalTilt_spec mn kp law r cl io hs x
  rcases I.eq_empty_or_nonempty with he|ne
  · funext j
    have hj : j ∉ I := by simp [he]
    exact (hon j hj).trans (hc j hj).symm
  have ch := scatter_chart mn r cl io
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have el := block_elliptic kp law.spec ch.sym dp ch.near r.patchable ne
  apply signed_unique kp el hs hon hc
  intro i hi
  have replace {d : Vec p} (hd : On d I) (td : Through Y I s d (extendI I x)) :
      (∑ j, (s i * patch P (scatter (trim Y)) I i j * s j) * d j) = extendI I x i := by
    refine Eq.trans ?_ (td i hi)
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ I
    · simp only [patch,hi,hj,and_self,if_true,scatter,mul_div_assoc]
    · simp only [hd j hj,mul_zero]
  exact (replace hon th).trans (replace hc tc).symm

end HD44.Six.Counts.SparseRank.Tiles
