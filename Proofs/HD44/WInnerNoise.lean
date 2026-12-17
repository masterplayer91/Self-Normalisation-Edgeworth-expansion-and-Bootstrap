import HD44.RDensityIntegral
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

def vertex (B : ℝ) (u : Fin p → Bool) : Vec p := fun j => if u j then B else -B

theorem noise_major (Y : Rows n p) {θ : Vec p} (hθ : ‖θ‖ ≤ B) (d : Vec p) (y : ℝ)
    (j : ι → Coord p) (w : Vec n) :
    ‖MarkLF.noiseBlock Y θ d y j w‖ ≤
      ∑ u : Fin p → Bool, ‖MarkLF.noiseBlock Y (vertex B u) 0 0 j w‖ := by
  let u : Fin p → Bool := fun k => decide (0 ≤ fitLinear Y k w)
  refine le_trans ?_ (single_le_sum (f := fun u =>
    ‖MarkLF.noiseBlock Y (vertex B u) 0 0 j w‖) (fun _ _ => norm_nonneg _) (mem_univ u))
  simp only [MarkLF.noiseBlock,norm_mul,Complex.norm_exp,Uniform.Cubic.pair,Complex.add_re,
    Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,
    zero_mul,sub_zero,add_zero]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr (sum_le_sum ?_)) (norm_nonneg _)
  intro k _
  have h : |θ k| ≤ B := (norm_le_pi_norm θ k).trans hθ
  by_cases pos : 0 ≤ fitLinear Y k w
  · simp only [vertex,u,decide_eq_true_eq,pos,if_true]
    exact mul_le_mul_of_nonneg_right (abs_le.mp h).2 pos
  · simp only [vertex,u,decide_eq_true_eq,pos,if_false]
    exact mul_le_mul_of_nonpos_right (abs_le.mp h).1 (le_of_not_ge pos)

theorem noise_cont {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    (Y : Rows n p) (hv : ν = W₁ ∨ ν = W₂) (j : ι → Coord p)
    {θ d : E → Vec p} {y : E → ℝ} (ct : Continuous θ) (cd : Continuous d) (cy : Continuous y) :
    Continuous (fun x => ∫ w,MarkLF.noiseBlock Y (θ x) (d x) (y x) j w ∂sample ν n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let B := ‖θ x‖ + 1
  have hi : Integrable (fun w => ∑ u : Fin p → Bool,
      ‖MarkLF.noiseBlock Y (vertex B u) 0 0 j w‖) (sample ν n) :=
    integrable_finset_sum _ fun u _ => (MarkLF.noise_integrable hv Y (vertex B u) 0 0 j).norm
  refine continuousAt_of_dominated
    (Eventually.of_forall fun z => (MarkLF.noise_integrable hv Y (θ z) (d z) (y z) j).aestronglyMeasurable)
    ?_ hi ?_
  · have he : ∀ᶠ z in 𝓝 x, ‖θ z‖ < B := ct.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖θ x‖ < B by unfold B;linarith))
    filter_upwards [he] with z hz
    exact Eventually.of_forall (noise_major Y (le_of_lt hz) (d z) (y z) j)
  · refine Eventually.of_forall fun w => ?_
    unfold MarkLF.noiseBlock Uniform.Cubic.pair
    fun_prop

end Inner

end HD44.Six.Counts.SparseRank.Tiles
