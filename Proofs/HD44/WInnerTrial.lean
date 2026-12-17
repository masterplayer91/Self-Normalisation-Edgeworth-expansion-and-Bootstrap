import HD44.WInnerNoise
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill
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

namespace Inner

theorem trial_cont {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    (Y : Rows n p) (q t : ℝ) (s : Vec p) (hv : ν = W₁ ∨ ν = W₂)
    {θ d : E → Vec p} {y : E → ℝ} (ct : Continuous θ) (cd : Continuous d) (cy : Continuous y) :
    Continuous (fun x => trialTaylor Y q t s (θ x) (d x) (y x) ν) := by
  have cθ : Continuous (fun x => signDir s (θ x)) := by unfold signDir; fun_prop
  have cδ : Continuous (fun x => signDir s (d x)) := by unfold signDir; fun_prop
  have cf (i : TrialPoly.Term p) : Continuous (fun x => MarkLF.faceCoef n
      (coefficients n (TrialPoly.chart Y q t)) (θ x) (d x) (y x) i) := by
    unfold MarkLF.faceCoef Uniform.Cubic.pair contract
    fun_prop
  unfold trialTaylor MarkLF.lowerTaylor
  apply continuous_finset_sum
  intro l _
  apply Continuous.div_const
  apply continuous_finset_sum
  intro f _
  unfold MarkLF.lowerWord
  split_ifs
  · exact (continuous_finset_prod _ fun i _ => cf (f i)).mul (noise_cont Y hv _ cθ cδ cy)
  · exact continuous_const

theorem extend_cont (I : Finset (Fin p)) (j : Fin p) :
    Continuous (fun x => extendI I x j) := by
  by_cases h : j ∈ I
  · simp only [extendI,dif_pos h]
    exact continuous_apply _
  · simp only [extendI,dif_neg h]
    exact continuous_const

theorem length_cont (I : Finset (Fin p)) : Continuous (len I) :=
  (continuous_finset_sum _ (fun j _ => (extend_cont I j).pow 2)).sqrt

theorem compact_ball (n : ℕ) (I : Finset (Fin p)) (R : ℝ) : IsCompact (innerBall n I R) := by
  let b := R*√(I.card:ℝ)*√(Dsize n p)
  let z := fun _ : I => b
  have sub : innerBall n I R ⊆ Set.Icc (-z) z := by
    intro x hx
    have h (i : I) : |x i| ≤ b := by
      refine le_trans ?_ hx
      apply Real.le_sqrt_of_sq_le
      have u := single_le_sum (f:=fun j => extendI I x j ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i.val)
      simpa [sq_abs,extendI,i.property] using u
    exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
  exact isCompact_Icc.of_isClosed_subset (isClosed_le (length_cont I) continuous_const) sub

end Inner

end HD44.Six.Counts.SparseRank.Tiles
