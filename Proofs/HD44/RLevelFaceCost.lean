import HD44.RLevelFaceHorizontal
import HD44.RLevelFace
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

/-- Convert fixed-level marked estimates to a weighted derivative estimate
for the implicit chart. The vertical edge of the top-level tree vanishes. -/
theorem marked_cost {J : Coord p → ℝ} (nn : ∀ i,0 ≤ J i)
    (eq : scatterAt Y x₀ = gram D) (ctrl : Tilt.Central n D q η T t)
    (loc : Location n p q T) (cn : 0 ≤ C) (hn : 0 ≤ H)
    (j : Fin p) (k : ℕ)
    (bd : let d := frame q J nn
          let z := (x₀,level Y q t x₀)
          d.cost z (k+1) true (rawRank Y) ≤ C ∧
          Dsize n p * markedHorizontal d z k (rawRank Y) ≤ C*q^2 ∧
          q * d.cost z (k+1) true (output Y q t j x₀) ≤ H ∧
          Dsize n p * markedHorizontal d z k (output Y q t j x₀) ≤ H*q) :
    √(Dsize n p) * (∑ u : Fin (k+1) → Coord p,
      toll J u * |entryD (chart Y q t j) x₀ (k+1) u|) ≤
      allowance (Winner.inverseCost η T) C H T k := by
  let z := (x₀,level Y q t x₀)
  let d := frame q J nn
  have qp := ctrl.gate.qp
  have r : q < level Y q t x₀ := by rw [level_eq eq]; exact ctrl.interior
  have hr := raw_smooth eq ctrl (qp.trans r)
  have sl := raw_slope eq ctrl
  have ip := (Winner.inv_pos ctrl.gate.ep ctrl.gate.tp).le
  have hp : 0 < vert (rawRank Y) z := pos_of_mul_pos_right (qp.trans_le sl) ip
  have inv : |(along (d.axis none) (rawRank Y) z)⁻¹| ≤ Winner.inverseCost η T := by
    rw [Frame.axis_along (t:=q⁻¹) _ _ rfl,mul_inv_rev,inv_inv,←div_eq_inv_mul,
      abs_of_pos (div_pos qp hp)]
    exact (div_le_iff₀ hp).mpr sl
  have sc : ContDiffAt ℝ ∞ (fun z : Spec p => scatterAt Y z.1 j j) z :=
    ((scatter_smooth Y j j).comp contDiff_fst).contDiffAt
  have hg : ContDiffAt ℝ ∞ (output Y q t j x₀) z :=
    ((contDiffAt_snd.mul (sc.sqrt (diag_pos eq ctrl.gate.safeX j).ne')).div_const _).sub
      contDiffAt_const
  obtain ⟨c,br,bg,ba⟩ := bd
  have b := tree_price nn hr hg (level_smooth eq ctrl) hp.ne' (graph_level eq ctrl) q (k+1)
  have h := b.trans (marked_tree (d:=d) hr hp.ne' (t:=q⁻¹) rfl (inv_ne_zero qp.ne') hg inv c)
  have dp : 0 < Dsize n p := zero_lt_one.trans_le size_lb
  have h' := (mul_le_mul_of_nonneg_left h (sqrt_nonneg (Dsize n p))).trans
    (scalar_budget ip cn hn loc.sp dp loc.up k (markedHorizontal_nn d z k _) bg ba br)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)) h'
  apply sum_le_sum
  intro u _
  have a : entryD (restrictGraph (level Y q t) (output Y q t j x₀)) x₀ (k+1) u =
      entryD (chart Y q t j) x₀ (k+1) u :=
    subtract_constant (chart_smooth eq ctrl j) (chart Y q t j x₀) (by omega) u
  rw [a]

/-- Fixed-level inputs for the center coefficient estimates, with the first
horizontal direction counted in the incidence budget. -/
def MarkedCenterPrices (Y : Rows n p) (q t : ℝ) (wt : Weights p A) (C H : ℝ) :=
  ∀ j r : Fin p, ∀ a : ℝ, ∀ ha : 0 ≤ a, a * (wt.w r + if r = j then 1 else 0) ≤ 1 →
    let d := frame q (marking covar r a) (marking_nn covar r ha)
    let z := ((0 : Arr p),level Y q t 0)
    ∀ k : ℕ, k ≤ 2 →
      d.cost z (k+1) true (rawRank Y) ≤ C ∧
      Dsize n p * markedHorizontal d z k (rawRank Y) ≤ C*q^2 ∧
      q * d.cost z (k+1) true (output Y q t j 0) ≤ H ∧
      Dsize n p * markedHorizontal d z k (output Y q t j 0) ≤ H*q

end HD44.Six.Counts.SparseRank.TrialPoly
