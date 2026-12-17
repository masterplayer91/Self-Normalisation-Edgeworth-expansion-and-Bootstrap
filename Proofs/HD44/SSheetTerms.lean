import HD44.SSheetSlots
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {D : Rows p p}
variable {q t M κ K η b ρ T A B C a H : ℝ} {F : Counts.Mat p} {W : Weights p C}
variable {x₀ : Slot p → ℝ} {I : Finset (Fin p)}
variable {δ L r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
variable {f g : E → ℝ} {z : E}

variable {s v : ℝ} {Y : Rows n p} {l : Fin p}
open TrialPoly (pulse)

namespace Sheet

lemma item_cost (d : Jet.Frame ι E) (z : E) (a : ℝ) (ha : |a| ≤ 1)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (prices : Prices d z g A) (an : 0 ≤ A) :
    d.cost z 4 true (fun y => a * (f y * g y)) ≤
      sheetPrice * (d.cost z 4 true f + A * d.cost z 4 false f) := by
  rw [TrialPoly.scale_cost d z a 4 true (hf.mul hg)]
  refine (mul_le_of_le_one_left (d.pos _ _ _ _) ha).trans ?_
  have u := mul_le_mul_of_nonneg_left prices.1 (d.pos z 4 true f)
  have v := mul_le_mul_of_nonneg_left prices.2 (d.pos z 4 false f)
  refine (marked_product d z hf hg 4).trans ?_
  unfold pair sheetPrice
  linarith only [u,v,d.off z 4 true f,mul_nonneg an (d.pos z 4 false f)]

lemma coeff_smooth (eq : scatter P n x₀ = gram D) (h : Central n D q η T a)
    (hi : I.card ≤ order n p) {m : ℕ} (L : Fin m → Fin p → Params p)
    (t : Jet.Tuple p m) :
    ContDiffAt ℝ ∞ (coeff P n q a I L t) x₀ := by
  have sm := block_regular h.gate.safeX h.reg
  have ev := event_regular h.gate.safeX h.reg
  exact (smooth_partial (joint_response eq h sm ev hi) _).div_const _

lemma contraction (eq : scatter P n x₀ = gram D) (h : Central n D q η T a)
    (hi : I.card ≤ order n p) (hk : k ≤ 3) (l : Fin p) (sn : 0 ≤ s)
    {m : ℕ} (L : Fin m → Fin p → Params p)
    (G : (Slot p → ℝ) → Jet.Tuple p m → ℝ) (c : ℝ) (hc : |c| ≤ 1)
    (gs : ∀ t, ContDiffAt ℝ ∞ (fun y => G y t) x₀)
    (pr : ∀ t, Prices (slotFrame (mark l s) (mark_nn l sn)) x₀ (fun y => G y t)
      (∑ i, pulse l s (t i))) :
    positiveCost (slotFrame (mark l s) (mark_nn l sn)) x₀ k
      (fun y => ∑ t, c * (coeff P n q a I L t y * G y t)) ≤
      sheetPrice * costSum P n q a I L x₀ l s sn := by
  let d := slotFrame (mark l s) (mark_nn l sn)
  let F := fun (t : Jet.Tuple p m) y => c * (coeff P n q a I L t y * G y t)
  have u := coeff_smooth eq h hi L
  have sm (t) (_ : t ∈ univ) : ContDiffAt ℝ ∞ (F t) x₀ :=
    contDiffAt_const.mul ((u t).mul (gs t))
  refine (d.layer x₀ k true (fun y => ∑ t, F t y)).trans ?_
  refine (d.increase x₀ (show k+1 ≤ 4 by omega) true _).trans ?_
  refine (d.cost_sum x₀ univ F sm 4 true).trans ?_
  unfold costSum
  dsimp only
  rw [mul_sum]
  exact sum_le_sum fun t _ => item_cost d x₀ c hc (u t) (gs t) (pr t)
    (sum_nonneg fun _ _ => pulse_nn l sn _)

end Sheet

end HD44.Six.Osc.Cubic.Observed.Canon
