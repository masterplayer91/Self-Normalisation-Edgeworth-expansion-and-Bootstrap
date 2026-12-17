import HD44.UTailChernoff
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Counts.SparseRank (order)
open Uniform.Cubic (cutoff_log small_order)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {F : Fin p → Cubic p}
variable {G B A L R t u : ℝ} {d : Cubic p} {j : Fin p}

theorem fullBase_bound (lg : 2 ≤ logInv n p) (kp : 1 ≤ (k:ℝ)) (ko : k ≤ order n p)
    (sc : ∀ j, (F j).Scale n P j B) (G : ℝ) :
    (sample P n).real (fullBase n F (fun j => (F j).shift) (fullRadius G B) n)ᶜ ≤
      exp (-G*((k:ℝ)*Dsize n p)) := by
  let D := Dsize n p
  let Z := -((G+B+2)*((k:ℝ)*D))
  let E := fun j (r : Fin (F j).count) =>
    {X : Rows n p | fullRadius G B < |(F j).value X r|}
  have e : (fullBase n F (fun j => (F j).shift) (fullRadius G B) n)ᶜ ⊆ ⋃ j,⋃ r,E j r := by
    intro X hx
    simp only [Set.mem_compl_iff,fullBase,Set.mem_setOf_eq,not_forall,not_le] at hx
    obtain ⟨j,r,h⟩ := hx
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨r,h⟩⟩
  have jpay (j : Fin p) : (sample P n).real (⋃ r,E j r) ≤ exp (B*D) * (2*exp Z) := by
    refine (measureReal_iUnion_fintype_le _).trans
      ((sum_le_sum (fun r _ => untilted_value (sc j) lg kp ko r G)).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (sc j).number (by positivity)
  refine (measureReal_mono e).trans ((measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (fun j _ => jpay j)).trans ?_))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have dp : 1 ≤ D := size_lb
  have dn := zero_le_one.trans dp
  have two : 2 ≤ exp D := by linarith only [dp,add_one_le_exp D]
  have pe : (p:ℝ) ≤ exp D := pdim
  refine (mul_le_mul pe (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two
    (exp_nonneg Z)) (exp_nonneg (B*D))) (by positivity) (exp_nonneg _)).trans ?_
  rw [←exp_add,←exp_add,←exp_add,exp_le_exp]
  have bn := zero_le_one.trans (sc 0).one
  have kd := le_mul_of_one_le_left dn kp
  change D + (B*D + (D + Z)) ≤ -G*((k:ℝ)*D)
  unfold Z
  linarith only [kd,mul_le_mul_of_nonneg_left kd bn]

/-- Uniform chart tail under the original sample law, simultaneously for
all admissible orders. The radius and rate cutoff do not depend on n or p. -/
theorem fullBase_rare (gn : 0 ≤ G) (bp : 1 ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ k : ℕ, 1 ≤ (k:ℝ) → k ≤ order n p →
    ∀ (P : RowLaw p) (F : Fin p → Cubic p), (∀ j, (F j).Scale n P j B) →
      (sample P n).real (fullBase n F (fun j => (F j).shift) R n)ᶜ ≤
        exp (-G*((k:ℝ)*Dsize n p)) := by
  refine ⟨fullRadius G B,fullRadius_nn gn bp,exp (-2)^4,by positivity,?_⟩
  intro n p _ _ rate k kp ko P F sc
  exact fullBase_bound (cutoff_log rate).le kp ko sc G

end HD44.Six.Osc.Retain
