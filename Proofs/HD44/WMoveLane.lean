import HD44.WMoveBound
import HD44.WMoveResponses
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

def moveTerm (Y : Rows n p) (q a : ℝ) (I : Finset (Fin p)) (diag : Bool)
    (L : Fin k → Fin p → Params p) (u : Tuple p k) :=
  jet (List.ofFn fun i => L i (u i))
    (if diag then liftDiag (trim Y) q a I else response n (trim Y) q a I) 0 / mu n p ^ k

theorem pulse_price_nn (j : Fin p) (sn : 0 ≤ s) (u : Tuple p k) :
    0 ≤ price (pulse j s) u := by
  apply add_nonneg zero_le_one
  apply sum_nonneg
  intro i _
  unfold pulse
  split <;> first | exact le_rfl | exact sn

theorem move_scale_bound (loc : Location n p q T) (hk : k ≤ 6) :
    (q / √(Dsize n p))^k ≤ (√T)^6 := by
  have pos := Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  have tp := zero_le_one.trans loc.Ap
  have sq : q / √(Dsize n p) ≤ √T := by
    apply (div_le_iff₀ pos).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt tp,sq_sqrt (zero_le_one.trans size_lb)]
    exact loc.up
  exact (pow_le_pow_left₀ (div_nonneg loc.sp.le pos.le) sq _).trans
    (pow_le_pow_right₀ (one_le_sqrt.mpr loc.Ap) hk)

namespace MoveData
variable (m : MoveData P F W Y D x₀ q η M K T κ β ρ A)
include m

theorem move_eq (pa : padded η a) (hi : I.card ≤ order n p)
    (diag : Bool) (L : Fin k → Fin p → Params p) (u : Tuple p k) :
    moveTerm Y q a I diag L u = (q / √(Dsize n p))^k *
      tangentWord P n q I diag L u ((x₀,0),cut n D q a) := by
  have h := m.h a pa
  have sm := block_regular h.gate.safeX h.reg
  have ep := Implicit.branch_zero (q:=q) (a:=a) m.eq
  have hr := Canon.rank_smooth m.eq h
  have hg := Canon.gauss_smooth m.eq h hi diag
  have nz : 0 < vert (Canon.rank P n) ((x₀,0),cut n D q a) :=
    pos_of_mul_pos_right (h.gate.qp.trans_le (Implicit.slope m.eq h sm))
      (Winner.inv_pos m.ep h.gate.tp).le
  have hu := Implicit.branch_smooth m.eq h sm
  have ef : (if diag then liftDiag (trim Y) q a I else response n (trim Y) q a I) =
      (fun z => restrictGraph (Implicit.branch P n q a) (Canon.gauss P n diag I) (x₀,z)) := by
    cases diag
    · exact move_response m.ey m.eq _ _ _
    · exact move_diag m.ey m.eq _ _ _
  rw [moveTerm,ef,tangentWord,←ep]
  rw [←ep] at hr hg nz
  rw [←graph_jet hr hg hu nz.ne' (Implicit.branch_near m.eq h sm)]
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ns := (div_pos (Real.sqrt_pos.mpr np) h.gate.qp).ne'
  have hf : ContDiffAt ℝ ∞ (restrictGraph (Implicit.branch P n q a)
      (Canon.gauss P n diag I)) (x₀,0) :=
    hg.comp (x₀,0) (contDiffAt_id.prodMk hu)
  have e := Implicit.scaled_mixed hf ns (mu n p) (fun i => L i (u i))
    (fun _ : Fin 0 => (0:Slot p → ℝ))
  simpa only [List.ofFn_zero,List.append_nil,jet,Implicit.scale_id] using e

theorem move_lane (pa : padded η a) (pt : padded η t) (ne : I.Nonempty)
    (hi : I.card ≤ order n p) (hk : k ≤ 6) (sl : SingleLane L)
    (size : LaneSize L) (diag : Bool) (sn : 0 ≤ s) (si : s * influence W I j ≤ 1) :
    (∑ u, price (pulse j s) u * |moveTerm Y q t I diag L u - moveTerm Y q a I diag L u|) ≤
      cover (table F q) (moveCore η M K T κ) I * |t-a| := by
  have h := words_move m.h pa pt (g:=tangentWord P n q I diag L)
    (fun _ pr => m.smooth_word pr hi diag L) (price (pulse j s)) (pulse_price_nn j sn)
    (fun _ pr => m.bounded_word pr hi hk sl size diag sn si)
  have hn := (sum_nonneg (s:=univ) fun u _ => mul_nonneg (pulse_price_nn j sn u)
    (abs_nonneg _)).trans h
  have nn := pow_nonneg (div_nonneg m.loc.sp.le (Real.sqrt_nonneg (Dsize n p))) k
  refine le_trans ?_ ((mul_le_mul (move_scale_bound m.loc hk) h
    (sum_nonneg fun u _ => mul_nonneg (pulse_price_nn j sn u) (abs_nonneg _))
    (by positivity)).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro u _
    rw [m.move_eq pt hi,m.move_eq pa hi,←mul_sub,abs_mul,abs_of_nonneg nn,mul_left_comm]
  · have bn := zero_le_one.trans (moveBase_one m.kp (zero_lt_one.trans_le m.loc.Ap) η M K)
    have cn := cover_nn (table_nn F q) bn I
    have hb := (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ)
      ((√T)^6 * Winner.inverseCost η T * moveLoss η M K T κ * 2)) cn).trans
      (cover_scale (B:=moveCore η M K T κ) bn ne (le_max_left _ _) le_rfl)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (abs_nonneg (t-a)))
    exact le_of_eq (by ring)
end MoveData

end HD44.Six.Counts.SparseRank.Tilt.Jet
