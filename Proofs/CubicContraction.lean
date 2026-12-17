import EdgeQuarticChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder EmpiricalCalibration

/-- Integrated signed trace of the correlation fit uses only actual third
moments of the row. No assumption concerning a square-integrable third tensor. -/
theorem cubic_contraction {p:ℕ}{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(Y:Ω→Vec p)
    (H R:M p)(f:ℝ)(m:Tensor3 p)
    (im:∀i j k,Integrable (fun x=>Y x i*Y x j*Y x k) μ)
    (mom:∀i j k,(∫x,Y x i*Y x j*Y x k ∂μ)=m i j k):
  (∫y,(∑k,(∑l,H k l)*Y y k)*varianceInfluence H R (Y y) ∂μ)/(2*f)=
    (∑k,(∑l,H k l)*(∑i,∑j,H i j*(m k i j-R i j*(m k i i+m k j j)/2)))/(2*f):=by
  let L:=fun (k i j:Fin p) (x:Ω)=>Y x k*corrInfluence (R i j) (Y x i) (Y x j)
  let T:=fun (k i j:Fin p) (x:Ω)=>Y x k*Y x i*Y x j
  have repr(k i j:Fin p)(x:Ω): L k i j x=T k i j x-(R i j/2)*(T k i i x+T k j j x):=by dsimp [L,T,corrInfluence];ring
  have il(k i j):Integrable (L k i j) μ:=by simp_rw [funext (repr k i j)];exact (im k i j).sub (((im k i i).add (im k j j)).const_mul _)
  have ex(k i j): (∫x,L k i j x ∂μ)=m k i j-R i j*(m k i i+m k j j)/2:=by
    simp_rw [funext (repr k i j)]
    have it:Integrable (fun x=>R i j/2*(T k i i x+T k j j x)) μ:=((im k i i).add (im k j j)).const_mul _
    rw [integral_sub (f:=T k i j) (im k i j) it,integral_const_mul,integral_add (f:=T k i i) (g:=T k j j) (im k i i) (im k j j)]
    simp only [T,mom];ring
  let Q:=fun k (x:Ω)=>∑i,∑j,H i j*L k i j x
  have iq(k i):Integrable (fun x=>∑j,H i j*L k i j x) μ:=integrable_finset_sum _ (fun j _=>(il k i j).const_mul _)
  have ia(k):Integrable (Q k) μ:=integrable_finset_sum _ (fun i _=>iq k i)
  have eq(k): (∫x,Q k x ∂μ)=∑i,∑j,H i j*(m k i j-R i j*(m k i i+m k j j)/2):=by
    unfold Q;rw [integral_finset_sum _ (fun i _=>iq k i)]
    apply Finset.sum_congr rfl;intro i _;rw [integral_finset_sum _ (fun j _=>(il k i j).const_mul _)]
    simp only [integral_const_mul,ex]
  have fml(x:Ω):(∑k,(∑l,H k l)*Y x k)*varianceInfluence H R (Y x)=∑k,(∑l,H k l)*Q k x:=by
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro k _
    rw [mul_assoc];congr 1
    dsimp [varianceInfluence,Q,L];simp only [Finset.mul_sum,mul_left_comm]
  simp_rw [fml];rw [integral_finset_sum _ (fun k _=>(ia k).const_mul _)]
  simp only [integral_const_mul,eq]

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.cubic_contraction
