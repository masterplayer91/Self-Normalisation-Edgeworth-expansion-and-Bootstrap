import HD44.WMoveWords
import HD44.WMoveDef
import HD44.RBlockPayment
import HD44.WMoveChart
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
open Osc.Cubic.Observed
open TrialPoly (pulse)
variable [NeZero n] [NeZero p]
variable {D : Rows p p} {x₀ : Slot p → ℝ} {j : Fin p} {a t s H J b r : ℝ}
  {W : Weights p C} {L : Fin k → Fin p → Params p} {diag : Bool}

structure MoveData (P : RowLaw p) (F : Mat p) (W : Weights p C) (Y : Rows n p)
    (D : Rows p p) (x₀ : Slot p → ℝ) (q η M K T κ β ρ A : ℝ) : Prop where
  mn : 0 ≤ M
  ep : 0 < η
  kp : 0 < κ
  ku : 0 < K
  law : Laws P M κ K β ρ
  fac : Factor P F
  loc : Location n p q T
  reg : Regime n p M κ
  ap : 1 ≤ A
  ba : moveBase η M K T κ ≤ A
  we : W.w = invoice F q A
  ey : gram (trim Y) = gram D
  eq : Osc.Cubic.Observed.scatter P n x₀ = gram D
  cl : withinChart P n M (gram D)
  h : ∀ r, padded η r → Central n D q η T r
  nl : ∀ i, (n:ℝ)/2 ≤ gram D i i
  lift : ∀ J : Finset (Fin p), J.card ≤ order n p → Nonempty (Controlled D J (4/κ))

namespace MoveData
variable (m : MoveData P F W Y D x₀ q η M K T κ β ρ A)
include m

theorem smooth_word (pa : padded η a) (hi : I.card ≤ order n p)
    (diag : Bool) (L : Fin k → Fin p → Params p) (u : Tuple p k) :
    ContDiffAt ℝ ∞ (tangentWord P n q I diag L u) ((x₀,0),cut n D q a) := by
  have h := m.h a pa
  have hp : 0 < vert (Canon.rank P n) ((x₀,0),cut n D q a) :=
    pos_of_mul_pos_right (h.gate.qp.trans_le (Implicit.slope m.eq h
      (block_regular h.gate.safeX h.reg))) (Winner.inv_pos m.ep h.gate.tp).le
  exact smooth_iterate (Canon.rank_smooth m.eq h) (Canon.gauss_smooth m.eq h hi diag) hp.ne' _

theorem charge_bound (pa : padded η a) (hi : I.card ≤ order n p)
    (sn : 0 ≤ s) (si : s * influence W I j ≤ 1) :
    obsCharge n D q a (Frame.tenPrice (Canon.wordPrice η T (4/κ))) (pulse j s) I ≤
      2 * cover (table F q) (moveBase η M K T κ) I := by
  have h := m.h a pa
  have ps : ∑ i ∈ I, pulse j s i ≤ 1 := by
    unfold pulse
    rw [sum_ite_eq']
    unfold influence at si
    split_ifs at si ⊢
    · linarith [mul_nonneg sn (W.nn j)]
    · norm_num
  have bn := zero_le_one.trans (Frame.tenPrice_one (Canon.wordPrice_one η T (4/κ)))
  have ch := diagonal_of_chart m.mn m.kp m.law m.fac m.loc m.reg m.cl h I hi
  unfold obsCharge
  refine (mul_le_mul (by linarith : 1+∑ i ∈ I,pulse j s i ≤ 2)
    (mul_le_mul_of_nonneg_left ch (pow_nonneg bn _)) (by positivity) (by norm_num)).trans_eq ?_
  simp only [cover,moveBase,mul_pow,mul_assoc]

theorem bounded_word (pa : padded η a) (hi : I.card ≤ order n p)
    (hk : k ≤ 6) (sl : SingleLane L) (size : LaneSize L) (diag : Bool)
    (sn : 0 ≤ s) (si : s * influence W I j ≤ 1) :
    (∑ u, price (pulse j s) u * |along (0,q⁻¹) (tangentWord P n q I diag L u)
      ((x₀,0),cut n D q a)|) ≤
      moveLoss η M K T κ * (2 * cover (table F q) (moveBase η M K T κ) I) := by
  have h := m.h a pa
  have bp := Canon.wordPrice_one η T (4/κ)
  have kp := m.kp
  have words := Canon.mixed_words m.eq h m.loc m.nl (by positivity : 0 ≤ 4/κ) m.lift size
  have sw : s * W.w j ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ sn) si
    unfold influence
    exact le_add_of_nonneg_right (by split <;> norm_num)
  have paid := obs_payment m.mn m.kp m.ku m.law m.fac m.loc m.reg m.cl h
    (zero_le_one.trans (Frame.tenPrice_one bp)) m.ba m.ap m.we j sn sw
  have rc := Canon.rank_cost m.eq h hk sl bp (words true) j sn paid
  have gc := Canon.gauss_cost_all hk sl bp (fun ne => words diag I ne hi) j sn
  let f := Canon.axes n q L j s sn
  let z : Canon.Full p := ((x₀,0),cut n D q a)
  have ip := Winner.inv_pos m.ep h.gate.tp
  have cn := (f.pos z _ _ _).trans rc
  have qp := h.gate.qp
  have slope := Implicit.slope m.eq h (block_regular h.gate.safeX h.reg)
  have hp : 0 < vert (Canon.rank P n) z := pos_of_mul_pos_right (qp.trans_le slope) ip.le
  have ha : |(along (f.axis none) (Canon.rank P n) z)⁻¹| ≤ Winner.inverseCost η T := by
    rw [Frame.axis_along (t:=q⁻¹) _ _ rfl,mul_inv_rev,inv_inv,←div_eq_inv_mul,
      abs_of_pos (div_pos qp hp)]
    exact (div_le_iff₀ hp).mpr slope
  have le : k+1 ≤ 10 := by omega
  have tree := f.vertTree_bound z (Canon.rank_smooth m.eq h) hp.ne' (s:=none) (t:=q⁻¹)
    rfl (inv_ne_zero qp.ne') (Canon.gauss_smooth m.eq h hi diag) ha k true
    ((f.increase z le true _).trans rc)
  refine (tangent_cost n q L j sn z diag).trans (tree.trans ?_)
  exact mul_le_mul (Implicit.loss_mono ip.le cn le)
    ((f.increase z le true _).trans (gc.trans (m.charge_bound pa hi sn si)))
    (f.pos z _ _ _) (Frame.loss_nn ip.le cn 10)
end MoveData

end HD44.Six.Counts.SparseRank.Tilt.Jet
