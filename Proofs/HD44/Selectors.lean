import HD44.Six
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

namespace Sel
abbrev block (n : ℕ) := Finset (Fin n)
def prob (s : ℝ) (S : block n) : ℝ :=
  (∏ _i ∈ S,s) * ∏ _i ∈ univ \ S, (1-s)
def avg (s : ℝ) (f : block n → ℝ) := ∑ S ∈ (univ : block n).powerset,prob s S * f S

theorem pos (sp : 0 ≤ s) (su : s ≤ 1) (S : block n) : 0 ≤ prob s S :=
  mul_nonneg (prod_nonneg (fun _ _ => sp)) (prod_nonneg (fun _ _ => sub_nonneg.mpr su))

theorem prod_id (s : ℝ) (a b : Fin n → ℝ) :
    avg s (fun S => (∏ i ∈ S,a i) * ∏ i ∈ univ \ S,b i) =
    ∏ i,(s * a i + (1-s) * b i) := by
  unfold avg prob
  rw [prod_add]
  apply sum_congr rfl
  intro i _
  simp only [prod_mul_distrib]
  ring

theorem mass (s : ℝ) : avg s (fun _ : block n => (1:ℝ)) = 1 := by
  simpa using prod_id s (fun _ : Fin n => (1:ℝ)) (fun _ => 1)

theorem gen (s : ℝ) (a : Fin n → ℝ) :
    avg s (fun S => exp (∑ i ∈ S,a i)) = ∏ i,(s * exp (a i) + (1-s)) := by
  simpa [Real.exp_sum] using prod_id s (fun i => exp (a i)) (fun _ => 1)


theorem incl (s : ℝ) (T : block n) :
    avg s (fun S => if T ⊆ S then 1 else 0) = s^T.card := by
  let b := fun i => if i ∈ T then (0:ℝ) else 1
  have h (S : block n) : (if T ⊆ S then (1:ℝ) else 0) =
      (∏ _i ∈ S,(1:ℝ)) * ∏ i ∈ univ \ S,b i := by
    rw [prod_const_one,one_mul]
    split_ifs with z
    · exact (prod_eq_one (fun i hi => if_neg (fun e => (mem_sdiff.mp hi).2 (z e)))).symm
    obtain ⟨i,hi,ne⟩ := Set.not_subset.mp (show ¬ (T : Set (Fin n)) ⊆ S from z)
    exact (prod_eq_zero (f:=b) (mem_sdiff.mpr ⟨mem_univ i,ne⟩) (if_pos hi)).symm
  have q (i : Fin n) : s*1+(1-s)*b i = if i ∈ T then s else 1 := by
    by_cases hi : i ∈ T <;> simp [b,hi]
  simp_rw [h,prod_id,q,prod_ite_mem,univ_inter,prod_const]

theorem moment (sp : 0 ≤ s) (su : s ≤ 1) (a b : Fin n → ℝ)
    (cap : ∀ i, exp (a i) ≤ 1 + b i) :
    avg s (fun S => exp (∑ i ∈ S,a i)) ≤ exp (s * ∑ i,b i) := by
  rw [gen,mul_sum,Real.exp_sum]
  refine prod_le_prod (fun i _ => add_nonneg (by positivity) (sub_nonneg.mpr su)) ?_
  intro i _
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left (cap i) sp]) (add_one_le_exp _)

theorem lower (sp : 0 ≤ s) (su : s ≤ 1) {d : Fin n → ℝ}
    (dn : ∀ i, 0 ≤ d i) (du : ∀ i, d i ≤ 1) :
    avg s (fun S => exp (-(∑ i ∈ S,d i))) ≤ exp (-(s*(∑ i,d i))/2) := by
  have h (i) : exp (-(d i)) ≤ 1 + -(d i)/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have u := du i
    have z := mul_le_mul_of_nonneg_right (add_one_le_exp (d i)) (show 0 ≤ 1 + -(d i)/2 by linarith)
    nlinarith [dn i]
  simpa only [←sum_div,sum_neg_distrib,←mul_div_assoc,mul_neg] using
    moment sp su (fun i => -d i) (fun i => -(d i)/2) h

theorem upper (sp : 0 ≤ s) (su : s ≤ 1) {a : Fin n → ℝ}
    (an : ∀ i, 0 ≤ a i) (au : ∀ i, a i ≤ 1/2) :
    avg s (fun S => exp (∑ i ∈ S,a i)) ≤ exp (s*(2*∑ i,a i)) := by
  have h (i) : exp (a i) ≤ 1 + 2*a i := by
    have u := au i
    refine (exp_bound_div_one_sub_of_interval (an i) (by linarith)).trans ?_
    apply (div_le_iff₀ (by linarith : 0 < 1-a i)).mpr
    nlinarith [an i]
  simpa only [←mul_sum] using moment sp su a (fun i => 2*a i) h
end Sel

end HD44.Six
