import HD44.RBlockPaymentSum
import HD44.RBlockObserved
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet
open TrialPoly (frame horizontal pulse costPrice costPrice_one)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {D : Rows p p}
variable {q t M κ K η b ρ T A B C a H : ℝ} {F : Counts.Mat p} {W : Weights p C}
variable {x₀ : Slot p → ℝ} {I : Finset (Fin p)}
variable {δ L r : ℝ}

/-- Transfer pointwise chart estimates to the actual shifted graph.
Centrality is needed at the corrected probability, including at the origin. -/
theorem observed_ranks_of_charts (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η r K) (rp : 0 < r)
    (rs : goalRate n p < relativeWindow η M K T κ L r)
    (ac : a ∈ Set.Icc η (1-η))
    (lp : 1 ≤ L) (rel : RelativeCosts P n M q a L)
    (start : ∀ (D : Rows p p) (t : ℝ), Regime n p M κ → withinChart P n M (gram D) →
      Central n D q η T t → scatter P n 0 = gram D →
      let y := ((0 : Slot p → ℝ), cut n D q t)
      let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
      rankTotal P n (d.cost y 4 true) ≤ H ∧
        Dsize n p * rankTotal P n (horizontal d y 2) ≤ H * q^2)
    (marked : ∀ (D : Rows p p) (x : Slot p → ℝ) (t : ℝ), Regime n p M κ →
      withinChart P n M (gram D) → Central n D q η T t → scatter P n x = gram D →
      ∀ k : Fin p, ∀ v : ℝ, ∀ vn : 0 ≤ v, v * W.w k ≤ 1 →
        rankTotal P n ((frame q (mark k v) (mark_nn k vn)).cost (x,cut n D q t) 4 true) ≤ H) :
    OriginRank P n q a (H * √T) ∧ LineRank P n M q a δ W H := by
  obtain ⟨sm,tiny,room⟩ := window_bills mn ep rp rs
  have cost := cost_of_relative mn ep kp ku law loc pos tiny sm ac lp rel
  have reg := regime mn kp (lt_min_iff.mp sm).1
  constructor
  · obtain ⟨D,e,_,h'⟩ := origin_chart mn ep kp ku law loc pos tiny sm ac cost room
    have cl : withinChart P n M (gram D) := by
      rw [←e]
      exact close_zero mn law.mom reg.small
    have c := start D _ reg cl h' e
    unfold OriginRank graphAt
    rw [level_exact e]
    exact obs_rank_scale loc _ _ c.1 c.2
  intro Y ok j v hv
  dsimp only
  intro k s sn hw
  obtain ⟨D,e,h⟩ := central_line mn ep kp ku law loc pos tiny sm ok.1 hv
  have cl := close_line mn law.mom reg.small ok.1 hv
  rw [e] at cl
  have b := (shift_estimate mn ep kp ku law loc pos tiny sm ac ok.1 cost v hv).trans room
  have sh : padded η (a-correctionAt P n q a (v • centered P Y)) := by
    apply central_shift ac
    rwa [sub_right_comm,sub_self,zero_sub,abs_neg]
  have hw' : s * W.w k ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by split <;> norm_num : (0:ℝ) ≤ if k=j then 1 else 0)) sn).trans hw
  unfold graphAt
  rw [level_exact e]
  exact marked D _ _ reg cl (h _ sh) e k s sn hw'

end HD44.Six.Osc.Cubic.Observed
