import HD44.WDecayCore
import HD44.WTaylor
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
open Uniform.Cubic (faceWave On signDir contract faceScore sign_norm sign_on)
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {M L K H B A κ y R W g c₀ δ : ℝ}
variable {I : Finset (Fin p)} {s θ d : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι] {q : ι → ℕ}

/-- The same annulus and cutoff work for any finite collection of cubic
monomials. There is no incidence restriction for this decay estimate. -/
theorem uniform_label_decay (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (bn : 0 ≤ B) (rn : 0 ≤ R) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d s : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 → (∀ j, |s j| = 1) →
    ∀ y : ℝ, H*√(I.card:ℝ)*√(Dsize n p) < y → y < c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
    ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i,q i ≤ 3) →
    ∀ (a : Fin p → ι → ℝ) (j : ∀ i,Fin (q i) → Fin p × Fin p), (∀ r,∑ i,|a r i| ≤ B) →
      ‖faceWave Y (MarkLF.pad j) a s θ d y ν‖ ≤ exp (-R*((I.card:ℝ)*Dsize n p)) :=
  annulus_core mn kn ln bn rn
    (MarkLF.uniform_allTaylor mn kp kn ln (by norm_num : (1:ℝ) ≤ 3*(3+2)))

/-- The annulus estimate for the actual fitted threshold polynomial. -/
theorem uniform_decay (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (bn : 0 ≤ B) (rn : 0 ≤ R) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d s : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 → (∀ j, |s j| = 1) →
    ∀ y : ℝ, H*√(I.card:ℝ)*√(Dsize n p) < y → y < c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
    ∀ q t : ℝ, (∀ j,∑ i, |coefficients n (chart Y q t) j i| ≤ B) →
      ‖faceWave Y (labels p) (coefficients n (chart Y q t)) s θ d y ν‖ ≤
        exp (-R*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨H,hp,c₀,cp,τ,tt,b⟩ := uniform_label_decay mn kp kn ln bn rn
  refine ⟨H,hp,c₀,cp,τ,tt,?_⟩
  intro n p hn hp' rate P Y std law des ν hv I ne io θ d s ht tp hd unit ss y lo hi q t mass
  have a := b n p rate P Y std law des ν hv I ne io θ d s ht tp hd unit ss y lo hi
    (Term p) faceDegree faceDegree_le (coefficients n (chart Y q t)) faceLabels mass
  rw [pad_labels] at a
  exact a

end HD44.Six.Counts.SparseRank.TrialPoly
