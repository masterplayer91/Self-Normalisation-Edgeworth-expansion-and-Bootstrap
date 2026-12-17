import EmpiricalCenteredBand
open MeasureTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.FittedTaylor
open PolynomialBandShift

/-- Global Taylor cost needed after extending the threshold off its regular
covariance neighborhood. Both the base mark and the displacement are free. -/
theorem tangent_cost {k:ℕ}(F:V k→ℝ)(L:V k→(V k→L[ℝ]ℝ))(B:V k→(V k→L[ℝ](V k→L[ℝ]ℝ)))
    (hf:∀v,HasFDerivAt F (L v) v)(hL:∀v,HasFDerivAt L (B v) v)
    {H:ℝ}(h0:0≤H)(bound:∀v,‖B v‖≤H)(v x:V k):
    |F (v+x)-F v-(L v) x|≤H*(∑i,(x i)^2):=by
  have lip(w:V k):‖L w-L v‖≤H*‖w-v‖:=
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun y _=>(hL y).hasFDerivWithinAt)
      (fun y _=>bound y) (mem_univ v) (mem_univ w)
  let G:=fun y:V k=>F y-L v y
  let S:=Metric.closedBall v ‖x‖
  have dG (w:V k):HasFDerivAt G (L w-L v) w:=(hf w).sub ((L v).hasFDerivAt)
  have va:v∈S:=Metric.mem_closedBall_self (norm_nonneg _)
  have vb:v+x∈S:=by simp [S,Metric.mem_closedBall,dist_eq_norm]
  have bb(w:V k)(hw:w∈S):‖L w-L v‖≤H*‖x‖:=by
    exact (lip w).trans (mul_le_mul_of_nonneg_left (show ‖w-v‖≤‖x‖ by simpa only [S,Metric.mem_closedBall,dist_eq_norm] using hw) h0)
  have raw:‖G (v+x)-G v‖≤(H*‖x‖)*‖v+x-v‖:=
    (convex_closedBall v ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun y _=>(dG y).hasFDerivWithinAt)
       bb va vb
  have xs:‖x‖≤sqrt (∑i,(x i)^2):=by
    apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
    intro i
    apply le_sqrt_of_sq_le
    simp only [Real.norm_eq_abs,sq_abs]
    exact single_le_sum (fun j _=>sq_nonneg (x j)) (mem_univ i)
  have sq:=pow_le_pow_left₀ (norm_nonneg _) xs 2
  rw [sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))] at sq
  have id:G (v+x)-G v=F (v+x)-F v-L v x:=by dsimp [G];rw [map_add];ring
  rw [id,show v+x-v=x by abel,Real.norm_eq_abs] at raw
  exact raw.trans ((show H*‖x‖*‖x‖=H*‖x‖^2 by ring).le.trans (mul_le_mul_of_nonneg_left sq h0))

/-- Coordinate coefficients used by the scalar affine row. -/
def coeff {k:ℕ}(L:V k →L[ℝ] ℝ):V k:=fun i=>L (Pi.single i 1)
theorem coeff_eval {k:ℕ}(L:V k →L[ℝ] ℝ)(x:V k): L x=∑i,coeff L i*x i:=by
  classical
  have v:x=∑i,x i • (Pi.single i 1:V k):=by
    ext j;simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs=>rw [v,map_sum]
  simp [coeff,mul_comm]
theorem coeff_bound {k:ℕ}(L:V k →L[ℝ] ℝ):‖coeff L‖≤‖L‖:=by
  classical
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have b:‖(Pi.single i 1:V k)‖≤1:=(pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr (fun j=>by by_cases h:i=j <;> simp [Pi.single_apply,h])
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left b (norm_nonneg L)).trans_eq (mul_one _))
end SelfNormalized.FittedTaylor
