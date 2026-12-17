import HD44.WTailPoint
import HD44.WRadial
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι] {l : Labels ι p} {a : Fin p → ι → ℝ}
variable {x : I → ℝ}

open TrialPoly (innerBall)

/-- One spatial truncation works for every block, every choice of signs
and either multiplier. The returned bound holds at all larger radii. -/
theorem fitted_tail (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K) (bp : 0 < B) (G : ℝ) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ (I : Finset (Fin p)), I.Nonempty → I.card ≤ order n p →
    ∀ σ, 0 < σ → σ ≤ 1 → 1 ≤ σ*(n:ℝ)^2 →
    ∀ (ι : Type) [Fintype ι] (l : Labels ι p) (a : Fin p → ι → ℝ),
      (∀ j, ∑ i, |a j i| ≤ B) →
    ∀ (u : I → Bool) (H : ℝ), H₀ ≤ H →
      (∫ x in (innerBall n I H)ᶜ, |fittedDensity Y l a ν I σ u x|) ≤
        exp (-G*((I.card:ℝ)*Dsize n p)) ∧
      ∀ t : Vec p, (∫ x in Uniform.Cubic.orthant I t \ innerBall n I H,
        |fittedDensity Y l a ν I σ u x|) ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨τ,tp,sz⟩ := one_cutoff mn kp bp.le zero_lt_one 1 1
  refine ⟨max 1 (2*(spatialCost K B+G+4)),le_max_left ..,min τ (Mill.limit 1 M K),
    lt_min tp (Mill.limit_pos _ _ _ mn),?_⟩
  intro n p hn hp rate P Y std law des ν hv I ine io σ sp su low ι inst l a ca u H hu
  obtain ⟨rate₁,rate₂⟩ := lt_min_iff.mp rate
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  have size := (sz n p rate₁ I.card ku io).2.1
  have reg := reg_of_limit mn zero_lt_one std rate₂ des
  have bd := fitted_spatial_point hv reg law bp kn size sp su low l ca u
  have mf := fitted_meas Y l a ν I σ u
  obtain ⟨hh,gp⟩ := max_le_iff.mp hu
  exact ⟨radial_tail ine hh gp mf bd,radial_orthant ine hh gp mf bd⟩

end HD44.Six.Counts.SparseRank.Tiles
