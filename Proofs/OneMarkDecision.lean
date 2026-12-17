import BoundedEndpointRates
open MeasureTheory Set Finset Real
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalContamination

/-- First-order change of any finite decision table, evaluated at the actual
set of contaminated rows. The bound counts ordered pairs of distinct marks. -/
theorem decision_linearization {I:Type*} [Fintype I] [DecidableEq I]
    (F:Finset I→ℝ)(unit:∀s,0≤F s ∧ F s≤1)(s:Finset I):
    |F s-F ∅-∑i∈s,(F {i}-F ∅)|≤(s.card:ℝ)*(s.card-1) :=by
  by_cases sm:s.card≤1
  · rcases Finset.card_le_one.mp sm with q
    by_cases em:s=∅
    · simp [em]
    · obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr em
      have one:s={i}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨hi,fun j hj=>q j hj i hi⟩
      simp [one]
  · have two:(2:ℝ)≤s.card:=by exact_mod_cast (show 2≤s.card by omega)
    have u:=(unit s);have o:=unit ∅
    have l: (0:ℝ)≤∑i∈s,F {i}:=sum_nonneg (fun i _=>(unit _).1)
    have v:(∑i∈s,F {i})≤s.card:=by simpa using (sum_le_sum (s:=s) (fun i _=>(unit {i}).2))
    rw [Finset.sum_sub_distrib];simp only [Finset.sum_const,nsmul_eq_mul]
    apply abs_le.2
    constructor
    · nlinarith only [u.1,o.1,v,mul_nonneg (sub_nonneg.mpr (show (1:ℝ)≤s.card by linarith)) o.1,
          mul_nonneg (show (0:ℝ)≤s.card by positivity) (sub_nonneg.mpr two)]
    · nlinarith only [u.2,l,o.2,mul_nonneg (sub_nonneg.mpr (show (1:ℝ)≤s.card by linarith)) (sub_nonneg.mpr o.2),
          mul_nonneg (show (0:ℝ)≤s.card by positivity) (sub_nonneg.mpr two)]

/-- The ordered-pair form exposes the two-coordinate probabilities in the
second-order error and avoids imposing symmetry on the procedure. -/
theorem decision_pair_bound {I:Type*} [Fintype I] [DecidableEq I]
    (F:Finset I→ℝ)(unit:∀s,0≤F s ∧ F s≤1)(s:Finset I):
    |F s-F ∅-∑i∈s,(F {i}-F ∅)|≤
      ∑i:I,∑j∈univ.erase i,if i∈s ∧ j∈s then (1:ℝ) else 0:=by
  apply (decision_linearization F unit s).trans_eq
  have inner (i:I):(∑j∈univ.erase i,if i∈s ∧ j∈s then (1:ℝ) else 0)=
      if i∈s then ((s.card:ℝ)-1) else 0:=by
    by_cases hi:i∈s
    · simp only [hi,true_and,if_true,←Finset.sum_filter]
      have e:(univ.erase i).filter (fun j=>j∈s)=s.erase i:=by ext j;simp [and_comm, and_left_comm]
      rw [e,Finset.sum_const,Finset.card_erase_of_mem hi];simp only [nsmul_eq_mul,mul_one]
      rw [Nat.cast_sub (Finset.one_le_card.mpr ⟨i,hi⟩)];norm_num
    · simp [hi]
  rw [sum_congr rfl (fun i _=>inner i),←Finset.sum_filter]
  simp
  ring
end SelfNormalized.EmpiricalContamination
#print axioms SelfNormalized.EmpiricalContamination.decision_pair_bound
