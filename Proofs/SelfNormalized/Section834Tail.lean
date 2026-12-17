import SelfNormalized.Section834Tilt
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

/-- The part outside the bounded central array is charged by column,
never by the total number of coordinates. -/
theorem tail_product (I : Finset (Fin n)) (v w : Fin n → ℝ) :
    (∑ i ∈ I, v i*w i)^2 ≤ (I.card:ℝ)*(∑ i, ((v i)^4 + (w i)^4)) := by
  have e := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => v i*w i)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans (sum_le_sum (g:=fun i => v i^4 + w i^4) ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ => by positivity))
  intro i _
  dsimp only
  nlinarith only [sq_nonneg (v i^2-w i^2),sq_nonneg (v i*w i)]

theorem gram_bill (I : Finset (Fin n)) (v w : Fin n → ℝ)
    (r q : ℝ) (count : (I.card:ℝ) ≤ K*D)
    (core : (r-q)^2 ≤ K*D/n) :
    D^2*((r+(∑ i ∈ I, v i*w i))-q)^2 ≤
      2*K*(D^3/n+D^3*(∑ i, v i^4)+D^3*(∑ i, w i^4)) := by
  have t := (tail_product I v w).trans (mul_le_mul_of_nonneg_right count
    (sum_nonneg (fun i _ => by positivity)))
  rw [sum_add_distrib] at t
  let z := ∑ i ∈ I, v i*w i
  have b : (r+z-q)^2 ≤ 2*(K*D/n+K*D*((∑ i,v i^4)+(∑ i,w i^4))) := by
    have l : z^2 ≤ K*D*((∑ i,v i^4)+(∑ i,w i^4)) := t
    nlinarith only [sq_nonneg (r-q-z),core,l]
  exact (mul_le_mul_of_nonneg_left b (sq_nonneg D)).trans_eq (by ring)

theorem split_cap_fee (kn : 0 ≤ K) (rn : 0 ≤ D) (v : Fin n → ℝ) {u : ℝ}
    (up : 0 < u) (small : u ≤ 1) (fail : u ≤ ∑ i, D*v i^4) (kp : 0 < K) :
    exp (K*∑ i, min 1 (D*v i^4)) ≤ (1+1/(K*u)) *
      (exp (K*∑ i, min 1 (D*v i^4))-1) := by
  have b : u ≤ ∑ i, min 1 (D*v i^4) := by
    by_cases e : ∀ i, D*v i^4 ≤ 1
    · simpa only [fun i => min_eq_right (e i)] using fail
    push_neg at e
    obtain ⟨i,hi⟩ := e
    have x := single_le_sum (s:=univ) (f:=fun i => min 1 (D*v i^4))
      (fun j _ => le_min zero_le_one (by positivity)) (mem_univ i)
    dsimp at x
    rw [min_eq_left hi.le] at x
    exact small.trans x
  have g := mul_le_mul_of_nonneg_left b kn
  have a : K*u ≤ exp (K*∑ i, min 1 (D*v i^4))-1 :=
    g.trans (by linarith only [add_one_le_exp (K*∑ i, min 1 (D*v i^4))])
  have h := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 1/(K*u))
  rw [one_div,inv_mul_cancel₀ (by positivity)] at h
  rw [add_mul,one_mul,one_div]
  linarith only [h]
#print axioms gram_bill
#print axioms split_cap_fee
end OrdinaryWildThreeHalves.Calibration.Endpoints
