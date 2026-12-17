import HD44.Danger
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

variable [NeZero n] [NeZero p] {x : Rows n p} {ν : ProbabilityMeasure ℝ}
    {ω : Weights p C} {J A B : ℝ}

def dominates (ω : Weights p C) := ∀ j, (p:ℝ)⁻¹ ≤ ω.w j
theorem incl_uniform (dom : dominates ω) (x : Rows n p) :
    budget n 0 (uniformWeights p) x ≤ budget n 0 ω x := by
  unfold budget bill
  exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (dom j) (col_nn le_rfl (by unfold widthScale; positivity) _ _))

def good (P : RowLaw p) (M K δ : ℝ) (ω : Weights p C) (x : Rows n p) :=
  regular P (Hcore n p) (mu n p) (logInv n p) (coreBound n p M) x ∧
  charge K x ≤ exp K * budget n 0 (uniformWeights p) x ∧ budget n 0 ω x < δ

def excluded (P : RowLaw p) (n : ℕ) (M K δ s η : ℝ) (ω : Weights p C) :=
  {x : Rows n p | ¬good P M K δ ω x ∨ ¬bothStable (changed x) s η x (trim x)}
def excConst (C J K M δ : ℝ) :=
  4 + (coeff K M + priceConst C 0 0 M / δ) + J*(1+coeff K M+exp K*M)

theorem exceptional (mn : 0 ≤ M) (kn : 0 ≤ K) (jp : 0 ≤ J) (dp : 0 < δ)
    (mom : Sixth (P:Measure (Vec p)) M) (sm : M*goalRate n p ≤ 1) (rs : goalRate n p < 1)
    (ω : Weights p C) (ht : obsTails P n K J s η) :
    (sample P n).real (excluded P n M K δ s η ω) ≤ excConst C J K M δ * goalRate n p := by
  have b := budget_exception (K:=0) le_rfl mn rs.le mom ω dp
  have c := deleted_control kn mn mom sm
  have d := regular_exception mn mom rs
  have m := obs_risk ht jp kn mn mom sm rs.le
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans
    (add_le_add d ((measureReal_union_le _ _).trans (add_le_add c b)))) m).trans_eq ?_))
  · intro x hx
    change (¬good P M K δ ω x ∨ _) at hx
    rcases hx with bad|bad
    · left;unfold good at bad
      exact or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun f =>
        le_of_not_gt fun y => bad ⟨not_not.mp h,le_of_not_gt f,y⟩
    exact Or.inr bad
  · unfold excConst;ring

def scale (J K : ℝ) := J*(2+exp K)
theorem rate_le (x : Rows n p) (ω : Weights p C) :
    goalRate n p ≤ budget n 0 ω x :=
  le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (ω.nn j)
    (col_nn le_rfl (by unfold widthScale; positivity) _ _))
theorem removed_le (dom : dominates ω) (x : Rows n p) :
    removed x ≤ budget n 0 ω x :=
  ((count_pay x).trans (sub_le_self _ goal_pos.le)).trans (incl_uniform dom x)

theorem shift_positive (jp : 0 ≤ J) (ω : Weights p C) (x : Rows n p) (K : ℝ) :
    0 ≤ scale J K * budget n 0 ω x :=
  mul_nonneg (by unfold scale; positivity) (budget_pos le_rfl _ _).le

theorem shift_enough (jp : 0 ≤ J) (dom : dominates ω) (x : Rows n p) (K : ℝ) :
    J*removed x ≤ scale J K * budget n 0 ω x := by
  apply (mul_le_mul_of_nonneg_left (removed_le dom x) jp).trans
  apply mul_le_mul_of_nonneg_right _ (budget_pos le_rfl ω x).le
  exact le_mul_of_one_le_right jp (by linarith [exp_pos K])

theorem risk_le (jp : 0 ≤ J) (dom : dominates ω) (ok : good P M K δ ω x)
    (ht : fitTails ν x K J s η) :
    (sample ν n).real (danger x s η) ≤ scale J K * budget n 0 ω x := by
  have m := ok.2.1.trans (mul_le_mul_of_nonneg_left (incl_uniform dom x) (exp_nonneg K))
  refine (fitted_risk ht).trans ?_
  unfold scale;rw [mul_assoc];apply mul_le_mul_of_nonneg_left _ jp
  linarith only [m,rate_le x ω,removed_le dom x]

theorem observed_move (jp : 0 ≤ J) (dom : dominates ω)
    (gauss : p*gaussTail s ≤ J) (st : bothStable (changed x) s η x (trim x))
    (K : ℝ) (lo : η ≤ t-scale J K*budget n 0 ω x) :
    (rawRank (trim x) ≤ t-scale J K*budget n 0 ω x → rawRank x ≤ t) ∧
    (rawRank x ≤ t → rawRank (trim x) ≤ t+scale J K*budget n 0 ω x) := by
  have bn := shift_positive jp ω x K
  have z := shift_enough jp dom x K
  constructor
  · intro q
    have e := move_both (x:=x) (y:=trim x) (z:=x) (fun j hj i => (trim_same x j hj i).symm)
      ⟨st.2,st.1⟩ gauss jp z bn lo q
    rwa [sub_add_cancel] at e
  exact move_both (trim_same x) st gauss jp z bn (lo.trans (sub_le_self _ bn))

end HD44.Six
