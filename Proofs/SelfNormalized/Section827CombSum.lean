import SelfNormalized.Section827CombMark
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p : ℕ} {K:ℝ}

variable {b:Fin n→ℝ}

theorem moment_products (hn:∀i,0≤b i) :
    (∑i,b i^5)*(∑i,b i^3) ≤ (∑i,b i^2)*(∑i,b i^6) ∧
    (∑i,b i^4)*(∑i,b i^3)^2 ≤ (∑i,b i^2)^2*(∑i,b i^6):=by
  let S:=fun k:ℕ=>∑i,b i^k
  have sn(k):0≤S k:=Finset.sum_nonneg fun i _=>pow_nonneg (hn i) _
  have h(k:ℕ):(S (k+1))^2≤S k*S (k+2):=by
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ:Finset (Fin n))
      (r:=fun i=>b i^(k+1)) (f:=fun i=>b i^k) (g:=fun i=>b i^(k+2))
      (fun i _=>pow_nonneg (hn i) _) (fun i _=>pow_nonneg (hn i) _)
      (fun i _=>by rw [←pow_mul,←pow_add];congr 1;omega)
  have s3:(S 3)^2≤S 2*S 4:=h 2
  have s4:(S 4)^2≤S 2*S 6:=by
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ:Finset (Fin n))
      (r:=fun i=>b i^4) (f:=fun i=>b i^2) (g:=fun i=>b i^6)
      (fun i _=>sq_nonneg _) (fun i _=>pow_nonneg (hn i) _) (fun i _=>by ring)
  have s5:(S 5)^2≤S 4*S 6:=h 4
  constructor
  · change S 5*S 3≤S 2*S 6
    apply le_of_sq_le_sq _ (mul_nonneg (sn _) (sn _))
    rw [mul_pow]
    refine (mul_le_mul s5 s3 (sq_nonneg _) (mul_nonneg (sn _) (sn _))).trans ?_
    exact le_trans (le_of_eq (show S 4*S 6*(S 2*S 4)=S 4^2*(S 2*S 6) by ring))
      ((mul_le_mul_of_nonneg_right s4 (mul_nonneg (sn _) (sn _))).trans_eq (by ring))
  change S 4*S 3^2≤S 2^2*S 6
  refine (mul_le_mul_of_nonneg_left s3 (sn _)).trans ?_
  rw [show S 4*(S 2*S 4)=S 4^2*S 2 by ring]
  exact (mul_le_mul_of_nonneg_right s4 (sn _)).trans_eq (by ring)

theorem mark_pair (hn:∀i,0≤b i) (size:∑i,b i^2≤K):
    (∑D∈(Finset.univ:Finset (Fin n)).powersetCard 2,(∏i∈D,b i^3)*(∑i∈D,b i^2)) ≤
      K*(∑i,b i^6):=by
  have h:=marked_sets (fun i=>b i^3) (fun i=>b i^2)
    (fun i=>pow_nonneg (hn i) _) (fun _=>sq_nonneg _) 1
  simp only [←pow_add,show (3:ℕ)+2=5 by decide,pow_one] at h
  exact h.trans ((moment_products hn).1.trans (mul_le_mul_of_nonneg_right size (by positivity)))

theorem mark_triple (hn:∀i,0≤b i) (size:∑i,b i^2≤K):
    (∑D∈(Finset.univ:Finset (Fin n)).powersetCard 3,(∏i∈D,b i^3)*(∑i∈D,b i)) ≤
      K^2*(∑i,b i^6):=by
  have h:=marked_sets (fun i=>b i^3) b (fun i=>pow_nonneg (hn i) _) hn 2
  simp only [←pow_succ,show (3:ℕ)+1=4 by decide] at h
  exact h.trans ((moment_products hn).2.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) size 2) (by positivity)))

theorem mark_single (hn:∀i,0≤b i):
    (∑D∈(Finset.univ:Finset (Fin n)).powersetCard 1,(∏i∈D,b i^3)*(∑i∈D,b i^3)) ≤
      ∑i,b i^6:=by
  have h:=marked_sets (fun i=>b i^3) (fun i=>b i^3) (fun i=>pow_nonneg (hn i) _)
    (fun i=>pow_nonneg (hn i) _) 0
  simpa only [←pow_add,show (3:ℕ)+3=6 by decide,pow_zero,mul_one] using h

#print axioms moment_products

end SelfNormalized.TwoRunBounds
end
