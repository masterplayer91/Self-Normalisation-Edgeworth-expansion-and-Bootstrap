import HD44.WInnerTrial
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

namespace Inner

variable {Θ : (I → ℝ) → Vec p}

theorem normalized_mem (v : I → ℝ) :
    (fun j => extendI I v j / len I v) ∈ Metric.closedBall (0 : Vec p) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have l : 0 ≤ len I v := sqrt_nonneg _
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg l]
  rcases l.eq_or_lt with e|lp
  · simp [←e]
  apply div_le_one_of_le₀ _ lp.le
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f:=fun j => extendI I v j^2) (fun _ _ => sq_nonneg _) (mem_univ j)

theorem pref_cont (ct : Continuous Θ) (σ : ℝ) :
    Continuous (fun z : (I → ℝ) × (I → ℝ) =>
      prefactor I (Θ z.1) (extendI I z.1) σ z.2) := by
  have ce (j : Fin p) := extend_cont I j
  have mc (j : Fin p) : Continuous (fun x => Θ x j) := (continuous_apply j).comp ct
  have cl := length_cont I
  unfold prefactor Uniform.Cubic.pair
  fun_prop

theorem wave_bound (Y : Rows n p) (q t : ℝ) (s : Vec p) (ct : Continuous Θ)
    (hv : ν = W₁ ∨ ν = W₂) (σ H R : ℝ) :
    ∃ B : ℝ, ∀ x ∈ innerBall n I R, ∀ v ∈ innerBall n I H,
      ‖tileWave Y q t s (Θ x) (extendI I x) ν I σ v‖ ≤ B := by
  let F := fun z : ((I → ℝ) × (I → ℝ)) × Vec p =>
    prefactor I (Θ z.1.1) (extendI I z.1.1) σ z.1.2 *
      trialTaylor Y q t s (Θ z.1.1) z.2 (len I z.1.2) ν
  have cf : Continuous F :=
    ((pref_cont ct σ).comp continuous_fst).mul
      (trial_cont Y q t s hv (ct.comp (continuous_fst.comp continuous_fst))
        continuous_snd ((length_cont I).comp (continuous_snd.comp continuous_fst)))
  have cmp := ((compact_ball n I R).prod (compact_ball n I H)).prod
    (isCompact_closedBall (0 : Vec p) 1)
  obtain ⟨B,hb⟩ := cmp.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨B,fun x hx v hv => ?_⟩
  exact hb ((x,v),_) ⟨⟨hx,hv⟩,normalized_mem v⟩

end Inner

end HD44.Six.Counts.SparseRank.Tiles
