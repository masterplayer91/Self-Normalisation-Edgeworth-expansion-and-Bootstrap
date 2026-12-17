import CorrectedResponseSize
import EmpiricalRankCubic
open MeasureTheory Finset Set Real
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification GrowingGaussian EmpiricalGaussian OperatorCylinder EmpiricalCalibration EmpiricalReservoir

private theorem mark_product_int {p:ℕ}{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→Vec p)
    (H R:M p)(z f:ℝ)(ix:∀i,Integrable (fun x=>X x i) μ)(im:∀i j k,Integrable (fun x=>X x i*X x j*X x k) μ)
    (i j:Fin p):Integrable (fun x=>X x i*(((X x j)^2-1)*z/2+quantileInfluence H R f (X x))) μ:=by
  let T:=fun x=>X x i*X x j*X x j
  have d:Integrable (fun x=>z/2*(T x-X x i)) μ:=((im i j j).sub (ix i)).const_mul (z/2)
  have v:=integrable_variance_mark μ X H R im i
  have q:Integrable (fun x=> -(X x i*varianceInfluence H R (X x))/(2*f)) μ:=v.neg.div_const _
  have ident(x):X x i*(((X x j)^2-1)*z/2+quantileInfluence H R f (X x))=z/2*(T x-X x i) + (-(X x i*varianceInfluence H R (X x))/(2*f)):=by dsimp only [T,quantileInfluence];ring
  simp_rw [ident];exact d.add q

/-- At the working population, the first covariance shift is minus the
empirical face-Jacobian contraction. The coefficient therefore matches the
same 'baseScore' used by the row Taylor and the fourth-moment remainder. -/
theorem operational_rank_cancellation {p:ℕ}{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→Vec (p+1))
    (R:Entries (p+1))(cov:secondRow μ X=R)(sy:∀i j,R i j=R j i)(unit:∀i,R i i=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (Matrix.of R) κ K)(ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η))
    (ix:∀i,Integrable (fun x=>X x i) μ)(me:∀i,∫x,X x i ∂μ=0)
    (im:∀i j k,Integrable (fun x=>X x i*X x j*X x k) μ)(h:ℝ):
    let m:=thirdRow μ X
    let s:FitState (p+1):=((R,a),m)
    let Q:=baseScore μ X h R a
    let D:=cumulantRank R a m-(∑i,∑j,criticalMark [i,j] (R,a)*covFirst μ X Q i j)/2
    (D=rawCubic s+biasCubic s) ∧ (D+fittedDensity (R,a)*quantCubic s=biasCubic s) ∧
      (D+fittedDensity (R,a)*doubleCubic s=0):=by
  intro m s Q D
  let J:=fun x=>populationJac R a (X x)
  have JQ:Q=J:=by funext x j;unfold Q baseScore J populationJac;rw [quadPart_center,cov]
  let A:=factorOf (Matrix.of R)
  let z:=critical A false a
  let H:M (p+1):=fun i j=>ddWord (factorBox A (fun _=>Iic z)) [i,j] 0
  let f:=thresholdDensity A z
  have ip(i j):Integrable (fun x=>X x i*J x j) μ:=by
    have e(x):J x j=((X x j)^2-1)*z/2+quantileInfluence H R f (X x):=row_jacobian R sy unit kp Kp sp ep eu ha (X x) j
    simp_rw [e];exact mark_product_int μ X H (Matrix.of R) z f ix im i j
  have ig(i j):Integrable (fun x=>J x i*X x j) μ:=by simpa only [mul_comm] using ip j i
  have cf(i j):rankCov μ X J i j= -covFirst μ X Q i j:=by
    unfold rankCov covFirst;rw [JQ,integral_add (ip i j) (ig i j)]
    have eq:(∫x,J x i*X x j ∂μ)=∫x,X x j*J x i ∂μ:=by simp only [mul_comm]
    rw [eq];ring
  have dt:cumulantRank R a m+covarianceRank μ X R a=D:=by
    dsimp only [D,covarianceRank];change _+(∑i,∑j,criticalMark [i,j] (R,a)*rankCov μ X J i j)/2=_
    simp_rw [cf,mul_neg,sum_neg_distrib];ring
  have out:=fitted_rank_cancellation μ X R sy unit kp Kp sp ep eu ha m me ix im (fun _ _ _=>rfl)
  rw [dt] at out
  exact out
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.operational_rank_cancellation
