import GaussianTailCoefficient
noncomputable section
namespace SelfNormalized.GaussianTailCoefficient
open Real Filter Set MeasureTheory ScalarEdgeworth DeletedGaussianTail Finset
open scoped Topology BigOperators
theorem normalized_polynomial (P : Polynomial ℝ) (D:ℕ) (hd:P.natDegree≤D) :
    Tendsto (fun x:ℝ=>(∫y in Ioi x,P.eval y*density y)/(x^D*Q x)) atTop (𝓝 (P.coeff D)) := by
  have piece (j:ℕ) (hj:j≤D):Tendsto (fun x:ℝ=>(P.coeff j*moment j x)/(x^D*Q x))
      atTop (𝓝 (if j=D then P.coeff j else 0)) := by
    by_cases same:j=D
    · subst j
      simpa [mul_div_assoc] using (normalized D).const_mul (P.coeff D)
    · have dj:D-j≠0:=by omega
      have inv:= (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow (D-j)
      simp only [zero_pow dj] at inv
      have h:=((normalized j).mul inv).const_mul (P.coeff j)
      simp only [mul_zero,if_neg same] at h ⊢
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
      change _ = _/(x^D*Q x)
      rw [show x^D=x^j*x^(D-j) by rw [←pow_add,Nat.add_sub_of_le hj]]
      rw [inv_pow]
      ring
  have H:=tendsto_finset_sum (range (D+1)) (fun j hj=>piece j (by have := Finset.mem_range.mp hj;omega))
  simp only [Finset.sum_ite_eq',Finset.mem_range,Nat.lt_succ_self,if_true] at H
  apply H.congr
  intro x
  rw [←sum_div]
  congr 1
  calc _ = ∫y in Ioi x, ∑ j ∈ range (D+1), P.coeff j * (y^j*density y) := by
             rw [integral_finset_sum _ (fun j _=>((weight_integrable j).const_mul _).integrableOn)]
             simp [moment,integral_const_mul]
       _ = _ := by
             apply setIntegral_congr_fun measurableSet_Ioi
             intro y _
             dsimp only
             rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) y,sum_mul]
             apply sum_congr rfl;intro j _;ring
end SelfNormalized.GaussianTailCoefficient
#print axioms SelfNormalized.GaussianTailCoefficient.normalized_polynomial
