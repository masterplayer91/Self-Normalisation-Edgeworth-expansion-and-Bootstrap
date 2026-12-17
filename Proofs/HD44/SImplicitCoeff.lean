import HD44.SImplicitGraph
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

theorem scale_id (n p : ℕ) [NeZero n] [NeZero p] (q : ℝ) :
    (mu n p * (√(n:ℝ)/q))⁻¹ = q / √(Dsize n p) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  rw [mu,sqrt_div dp.le,←mul_div_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr np).ne',inv_div]

variable [NeZero m]

theorem coeff_word (eq : scatter P n x₀ = gram D) (ctrl : Central n D q η T a)
    (sm : BlockRegular n (gram D)) (ev : EventRegular n (gram D))
    (hi : I.card ≤ order n p) (t : Jet.Tuple p d) (w : Fin l → Slot p) :
    jet (List.ofFn fun i => basisVec (w i)) (Canon.coeff P n q a I L t) x₀ =
    (q / √(Dsize n p))^d *
      jet (List.ofFn (fun i => ((0 : Slot p → ℝ), (√(n:ℝ) / q) • L i (t i))) ++
        List.ofFn (fun i => (basisVec (w i),(0:Params p))))
      (restrictGraph (branch P n q a) (Canon.gauss P n false I)) (x₀,0) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ns := (div_pos (Real.sqrt_pos.mpr np) ctrl.gate.qp).ne'
  have h := scaled_mixed (joint_response eq ctrl sm ev hi) ns (mu n p)
    (fun i => L i (t i)) (fun i => basisVec (w i))
  rw [scale_id] at h
  exact h

theorem coeff_slice (eq : scatter P n x₀ = gram D) (ctrl : Central n D q η T a)
    (sm : BlockRegular n (gram D)) (ev : EventRegular n (gram D))
    (hi : I.card ≤ order n p) (l : ℕ) :
    (∑ t : Jet.Tuple p d,∑ w : Fin l → Slot p,
      (1 + ((∑ i,pulse j s (t i)) + ∑ i,mark j s (w i))) *
        |jet (List.ofFn fun i => basisVec (w i)) (Canon.coeff P n q a I L t) x₀|) ≤
      (q / √(Dsize n p))^d *
      (Canon.axes n q L j s sn).tree ((x₀,0),cut n D q a)
        (Canon.rank P n) (d+l) true (Canon.gauss P n false I) := by
  have ep := branch_zero (q:=q) (a:=a) eq
  have rp := ctrl.gate.qp.trans ctrl.interior
  have hr := rank_smooth eq sm rp
  have hg := gauss_smooth eq ev rp hi
  have nz : 0 < vert (Canon.rank P n) ((x₀,0),cut n D q a) :=
    pos_of_mul_pos_right (ctrl.gate.qp.trans_le (slope eq ctrl sm))
      (Winner.inv_pos ctrl.gate.ep ctrl.gate.tp).le
  rw [←ep] at hr hg nz ⊢
  have h := word_bound (L:=L) (n:=n) (q:=q) (j:=j) (sn:=sn)
    hr hg (branch_smooth eq ctrl sm) nz.ne' (branch_near eq ctrl sm) l
  have nn := pow_nonneg (div_nonneg ctrl.gate.qp.le (Real.sqrt_nonneg (Dsize n p))) d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h nn)
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  rw [coeff_word eq ctrl sm ev hi,abs_mul,abs_of_nonneg nn,mul_left_comm]

end HD44.Six.Osc.Cubic.Observed.Implicit
