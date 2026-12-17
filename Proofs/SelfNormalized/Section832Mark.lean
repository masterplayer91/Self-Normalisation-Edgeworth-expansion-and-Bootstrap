import SelfNormalized.Section832Gate
open Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve.Mark
variable {ι : Type*} [Fintype ι] {w v : ι → ℝ}
variable {n : ℕ} {D K A α : ℝ}
set_option maxHeartbeats 1200000

def moment (w v : ι → ℝ) (k : ℕ) := ∑ j, w j*(v j)^k

theorem second (wn : ∀ j, 0 ≤ w j) (mass : ∑ j, w j ≤ 1) (v : ι → ℝ) :
    moment w v 2 ^ 2 ≤ moment w v 4 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun j => √(w j)) (fun j => √(w j)*v j^2)
  have f (j) : √(w j)*(√(w j)*v j^2) = w j*v j^2 := by
    rw [← mul_assoc,←sq,sq_sqrt (wn j)]
  have g (j) : (√(w j)*v j^2)^2 = w j*v j^4 := by rw [mul_pow,sq_sqrt (wn j),←pow_mul]
  simp_rw [f,g,fun j => sq_sqrt (wn j)] at h
  exact h.trans (mul_le_of_le_one_left (sum_nonneg (fun j _ => mul_nonneg (wn j) (by positivity))) mass)

theorem third (wn : ∀ j, 0 ≤ w j) (mass : ∑ j, w j ≤ 1) (v : ι → ℝ)
    (small : moment w v 4 ≤ 1) :
    moment w v 3 ^ 2 ≤ moment w v 4 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun j => √(w j)*v j) (fun j => √(w j)*v j^2)
  have f (j) : √(w j)*v j*(√(w j)*v j^2) = w j*v j^3 := by
    rw [mul_mul_mul_comm,←sq,sq_sqrt (wn j)]; ring
  have g (j) : (√(w j)*v j^2)^2 = w j*v j^4 := by rw [mul_pow,sq_sqrt (wn j),←pow_mul]
  have z (j) : (√(w j)*v j)^2 = w j*v j^2 := by rw [mul_pow,sq_sqrt (wn j)]
  simp_rw [f,g,z] at h
  have b : moment w v 2 ≤ 1 := by
    linarith only [(second wn mass v).trans small, sq_nonneg (moment w v 2 - 1)]
  exact h.trans (mul_le_of_le_one_left (sum_nonneg (fun j _ => mul_nonneg (wn j) (by positivity))) b)

def energy (D : ℝ) (w : ι → ℝ) (v : Fin n → ι → ℝ) :=
  D*∑ i, moment w (v i) 4

theorem mark_cap (wn : ∀ j, 0 ≤ w j) (mass : ∑ j, w j ≤ 1)
    (d1 : 1 ≤ D) (a : α^2*D ≤ A) (kn : 0 ≤ K)
    (v : Fin n → ι → ℝ) (m : Fin n → ℝ) (mn : ∀i, 0 ≤ m i)
    (fit : ∀i, m i ≤ |α| * K * (moment w (v i) 2 + moment w (v i) 3))
    (good : energy D w v ≤ 1) :
    D^2*(∑ i, m i^2) ≤ 4*A*K^2*energy D w v := by
  have dn : 0 ≤ D := zero_le_one.trans d1
  have nn (i) : 0 ≤ moment w (v i) 4 :=
    sum_nonneg fun j _ => mul_nonneg (wn j) (by positivity)
  have t : (∑ i, moment w (v i) 4) ≤ 1 :=
    (le_mul_of_one_le_left (sum_nonneg fun i _ => nn i) d1).trans good
  unfold energy
  rw [←mul_assoc,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have h := third wn mass (v i) ((single_le_sum (fun j _ => nn j) (mem_univ i)).trans t)
  have r := second wn mass (v i)
  have b : (moment w (v i) 2 + moment w (v i) 3)^2 ≤ 4*moment w (v i) 4 := by
    linarith only [h,r,sq_nonneg (moment w (v i) 2 - moment w (v i) 3)]
  have q := pow_le_pow_left₀ (mn i) (fit i) 2
  rw [mul_pow,mul_pow,sq_abs] at q
  refine (mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left b
    (by positivity))) (sq_nonneg D)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ K^2*D*moment w (v i) 4 by
    have := nn i; positivity)]
#print axioms mark_cap
end OrdinaryWildThreeHalves.AdaptiveSieve.Mark
