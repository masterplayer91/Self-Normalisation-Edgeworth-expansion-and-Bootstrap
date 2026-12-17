import SelfNormalized.Section834Tail
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

/-- Energy of rows in a set. -/
def lengthOn (z : Fin n → ℝ) (I : Finset (Fin n)) := √(∑ i ∈ I, (z i)^2)

theorem lengthOn_sq (z : Fin n → ℝ) (I : Finset (Fin n)) :
    (lengthOn z I)^2 = ∑ i ∈ I, (z i)^2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem partial_upper (z : Fin n → ℝ) (I : Finset (Fin n)) :
    (∑ i ∈ I, z i) ≤ √(I.card:ℝ)*lengthOn z I := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) z
  simp only [one_pow,sum_const,one_mul,nsmul_eq_mul,mul_one] at h
  apply le_of_sq_le_sq _ (by unfold lengthOn;positivity)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),lengthOn_sq]
  exact h

/-- Remove arbitrary terms from a self-normalized sum. On a strict
exceedance the surviving denominator is necessarily nonzero. -/
theorem surviving (z : Fin n → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (tp : 0 ≤ t) (size : (Iᶜ.card:ℝ) ≤ t^2)
    (hit : t < (∑ i, z i) / lengthOn z univ) :
    0 < lengthOn z I ∧ √(t^2-(Iᶜ.card:ℝ)) < (∑ i ∈ I, z i) / lengthOn z I := by
  have pos : 0 < lengthOn z univ := by
    refine lt_of_le_of_ne (by unfold lengthOn;positivity) ?_
    intro eq
    rw [←eq,div_zero] at hit
    exact not_lt.mpr tp hit
  let q := √(t^2-(Iᶜ.card:ℝ))
  let r := √(Iᶜ.card:ℝ)
  have qq : q^2 = t^2-(Iᶜ.card:ℝ) := sq_sqrt (sub_nonneg.mpr size)
  have rr : r^2 = (Iᶜ.card:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have len : (lengthOn z I)^2 + (lengthOn z Iᶜ)^2 = (lengthOn z univ)^2 := by
    simp only [lengthOn_sq,sum_add_sum_compl]
  have c : q*lengthOn z I + r*lengthOn z Iᶜ ≤ t*lengthOn z univ := by
    apply le_of_sq_le_sq _ (mul_nonneg tp pos.le)
    rw [mul_pow,←len,show t^2=q^2+r^2 by rw [qq,rr];ring]
    nlinarith only [sq_nonneg (q*lengthOn z Iᶜ-r*lengthOn z I)]
  have h : t*lengthOn z univ < (∑ i ∈ I, z i)+(∑ i ∈ Iᶜ,z i) := by
    rw [sum_add_sum_compl]
    exact (lt_div_iff₀ pos).mp hit
  have d : q*lengthOn z I < ∑ i ∈ I,z i := by
    have e : ∑ i ∈ Iᶜ,z i ≤ r*lengthOn z Iᶜ := partial_upper z Iᶜ
    linarith only [c,h,e]
  have posI : 0 < lengthOn z I := by
    refine lt_of_le_of_ne (by unfold lengthOn;positivity) ?_
    intro eq
    have j := partial_upper z I
    rw [←eq,mul_zero] at j d
    exact not_lt.mpr j d
  exact ⟨posI,(lt_div_iff₀ posI).mpr d⟩

#print axioms surviving
end OrdinaryWildThreeHalves.Calibration.Endpoints
