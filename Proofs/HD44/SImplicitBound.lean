import HD44.SImplicitCoeff
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Implicit
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction Counts.SparseRank Counts.SparseRank.Tilt
open Steps Counts.SparseRank.Tilt.Jet
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k d m l : ℕ}
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
variable {x : X} {v : V} {f : X × V → ℝ}
variable {B C A q s r a T η : ℝ}


open Canon
open TrialPoly (basisVec pulse)
variable {D : Rows m p} {P : RowLaw p} {I : Finset (Fin p)} {x₀ : Slot p → ℝ}
  {L : Fin d → Fin p → Params p} {j : Fin p} {sn : 0 ≤ s}
variable [NeZero n] [NeZero p]

def implicitPrice (η T C : ℝ) := 5*Jet.Frame.loss (Winner.inverseCost η T) C 10

theorem implicitPrice_nn (ep : 0 < η) (tp : 0 < T) (cn : 0 ≤ C) :
    0 ≤ implicitPrice η T C :=
  mul_nonneg (by norm_num) (Jet.Frame.loss_nn (Winner.inv_pos ep tp).le cn 10)

theorem loss_mono (an : 0 ≤ A) (cn : 0 ≤ C) : Monotone (Jet.Frame.loss A C) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Jet.Frame.loss]
  have inv := Jet.Frame.inv_nn an cn k
  exact le_mul_of_one_le_right (Jet.Frame.loss_nn an cn k) (le_add_of_nonneg_right (by positivity))

variable [NeZero m]

theorem tree_estimate (eq : scatter P n x₀ = gram D) (ctrl : Central n D q η T a)
    (sm : BlockRegular n (gram D)) (ev : EventRegular n (gram D))
    (hi : I.card ≤ order n p) (hd : d ≤ 6)
    (rc : (Canon.axes n q L j s sn).cost ((x₀,0),cut n D q a) (d+4) true (Canon.rank P n) ≤ C)
    (hl : l ≤ 4) :
    (Canon.axes n q L j s sn).tree ((x₀,0),cut n D q a) (Canon.rank P n) (d+l) true
      (Canon.gauss P n false I) ≤
      Jet.Frame.loss (Winner.inverseCost η T) C 10 *
        (Canon.axes n q L j s sn).cost ((x₀,0),cut n D q a) (d+4) true
          (Canon.gauss P n false I) := by
  let F := Canon.axes n q L j s sn
  let z : Canon.Full p := ((x₀,0),cut n D q a)
  have rp := ctrl.gate.qp.trans ctrl.interior
  have hr := rank_smooth eq sm rp
  have hg := gauss_smooth eq ev rp hi
  have ip := Winner.inv_pos ctrl.gate.ep ctrl.gate.tp
  have cn := (F.pos z _ _ _).trans rc
  have qp := ctrl.gate.qp
  have hp : 0 < vert (Canon.rank P n) z :=
    pos_of_mul_pos_right (qp.trans_le (slope eq ctrl sm)) ip.le
  have ha : |(along (F.axis none) (Canon.rank P n) z)⁻¹| ≤ Winner.inverseCost η T := by
    rw [Jet.Frame.axis_along (t:=q⁻¹) _ _ rfl,mul_inv_rev,inv_inv,←div_eq_inv_mul,
      abs_of_pos (div_pos qp hp)]
    exact (div_le_iff₀ hp).mpr (slope eq ctrl sm)
  have le := Nat.add_le_add_left hl d
  have h := F.tree_bound z hr hp.ne' (s:=none) (t:=q⁻¹) rfl (inv_ne_zero qp.ne')
    hg ha (d+l) true ((F.increase z le true _).trans rc)
  exact h.trans (mul_le_mul (loss_mono ip.le cn (by omega)) (F.increase z le true _)
    (F.pos z _ _ _) (Jet.Frame.loss_nn ip.le cn 10))

/-- Control all normalized lane coefficients and the four horizontal slot orders.
The factor five counts orders zero through four. -/
theorem costSum_bound (eq : scatter P n x₀ = gram D) (ctrl : Central n D q η T a)
    (hi : I.card ≤ order n p) (hd : d ≤ 6)
    (rc : (Canon.axes n q L j s sn).cost ((x₀,0),cut n D q a) (d+4) true (Canon.rank P n) ≤ C) :
    Canon.costSum P n q a I L x₀ j s sn ≤ (q / √(Dsize n p))^d * implicitPrice η T C *
      (Canon.axes n q L j s sn).cost ((x₀,0),cut n D q a) (d+4) true
        (Canon.gauss P n false I) := by
  have sm := block_regular ctrl.gate.safeX ctrl.reg
  have ev := event_regular ctrl.gate.safeX ctrl.reg
  have nn := pow_nonneg (div_nonneg ctrl.gate.qp.le (Real.sqrt_nonneg (Dsize n p))) d
  unfold Canon.costSum
  simp only [with_fee,slotFrame]
  rw [sum_comm]
  let G := (Canon.axes n q L j s sn).cost ((x₀,0),cut n D q a) (d+4) true
    (Canon.gauss P n false I)
  let H := (q / √(Dsize n p))^d * (Jet.Frame.loss (Winner.inverseCost η T) C 10 * G)
  refine le_trans (b := ∑ _ ∈ Finset.range (4+1),H) ?_ ?_
  · apply sum_le_sum
    intro l hl
    have h := Nat.le_of_lt_succ (mem_range.mp hl)
    exact (coeff_slice eq ctrl sm ev hi l).trans (mul_le_mul_of_nonneg_left
      (tree_estimate eq ctrl sm ev hi hd rc h) nn)
  · rw [sum_const,card_range,nsmul_eq_mul]
    unfold H G implicitPrice
    push_cast
    exact le_of_eq (by ring)

end HD44.Six.Osc.Cubic.Observed.Implicit
