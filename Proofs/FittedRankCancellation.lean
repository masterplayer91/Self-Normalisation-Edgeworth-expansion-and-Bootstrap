import PriceRankContraction
open MeasureTheory Finset Set Real
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification GrowingGaussian EmpiricalGaussian OperatorCylinder EmpiricalCalibration
open GaussianOrthant (covariance_precision_bounds)

theorem two_marks_symm {p:ℕ}(F:Tilt p→ℝ)(q:Tilt p)(reg:ContDiffAt ℝ 2 F q)(i j:Fin p):
    jetMark F [i,j] q=jetMark F [j,i] q:=by
  let v:=fun i:Fin p=>((0:Entries p),-axis i)
  have d:DifferentiableAt ℝ (fderiv ℝ F) q:=(reg.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have e(i j:Fin p):jetMark F [i,j] q=(fderiv ℝ (fderiv ℝ F) q) (v i) (v j):=by
    change (fderiv ℝ (fun a=>fderiv ℝ F a (v j)) q) (v i)=_
    rw [fderiv_clm_apply d (differentiableAt_const (v j))];simp
  rw [e,e];exact reg.isSymmSndFDerivAt (by simp) _ _

theorem critical_hessian_symmetric {p:ℕ}(R:Entries (p+1))(sy:∀i j,R i j=R j i)(unit:∀i,R i i=1)
    {κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (Matrix.of R) κ K)(a:ℝ)(i j:Fin (p+1)):
    criticalMark [i,j] (R,a)=criticalMark [j,i] (R,a):=by
  let M:=Matrix.of R
  have cor:CubeDensityChart.corrEntries R=R:=by funext b c;simp [CubeDensityChart.corrEntries,EmpiricalGaussian.standardized,unit]
  obtain ⟨_,_,lo,_⟩:=covariance_precision_bounds M sy kp Kp (fun x=>(sp x).1) (fun x=>(sp x).2)
  unfold criticalMark;rw [cor]
  exact two_marks_symm _ _ (shifted_smooth M⁻¹ _ _ (inv_pos.mpr Kp) lo 2) i j

def populationJac {p:ℕ}(R:Entries p)(a:ℝ)(Y:Vec p)(j:Fin p):ℝ:=
  (fderiv ℝ (fittedThreshold j) (R,a)) (rowScatter R Y,0)
def cumulantRank {p:ℕ}(R:Entries p)(a:ℝ)(m:Tensor3 p):ℝ:=
  (∑i,∑j,∑k,m i j k*criticalMark [i,j,k] (R,a))/6
def covarianceRank {Ω:Type*}[MeasurableSpace Ω]{p:ℕ}(μ:Measure Ω)(X:Ω→Vec p)(R:Entries p)(a:ℝ):ℝ:=
  (∑i,∑j,criticalMark [i,j] (R,a)*rankCov μ X (fun x=>populationJac R a (X x)) i j)/2

/-- Cancellation at one deterministic parent, including every empirical
parent conditional on its rows. The form of the answer only requires its
actual third tensor. The Hessian, cubic and variance-shift coefficients
are all taken at the same Gaussian rank. -/
theorem fitted_rank_cancellation {p:ℕ}{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→Vec (p+1))
    (R:Entries (p+1))(sy:∀i j,R i j=R j i)(unit:∀i,R i i=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (Matrix.of R) κ K)(ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η))
    (m:Tensor3 (p+1))(me:∀i,∫x,X x i ∂μ=0)(ix:∀i,Integrable (fun x=>X x i) μ)
    (im:∀i j k,Integrable (fun x=>X x i*X x j*X x k) μ)(mom:∀i j k,(∫x,X x i*X x j*X x k ∂μ)=m i j k):
    let Q:FitState (p+1):=((R,a),m)
    let D:=cumulantRank R a m+covarianceRank μ X R a
    D=rawCubic Q+biasCubic Q ∧
    D+fittedDensity (R,a)*quantCubic Q=biasCubic Q ∧ D+fittedDensity (R,a)*doubleCubic Q=0:=by
  intro Q D
  let A:=factorOf (Matrix.of R)
  let H:M (p+1):=fun i j=>criticalMark [i,j] (R,a)
  let z:=upperScatterRadius (R,a)
  let f:=fittedDensity (R,a)
  have cor:CubeDensityChart.corrEntries R=R:=by funext b c;simp [CubeDensityChart.corrEntries,EmpiricalGaussian.standardized,unit]
  have sm:(Matrix.of R).transpose=Matrix.of R:=Matrix.ext (fun b c=>sy c b)
  have gr:gram A=Matrix.of R:=gram_factorOf _ (ps_of_spectrum _ sm kp.le sp)
  have gc:gram A=Matrix.of (CubeDensityChart.corrEntries R):=by rw [cor,gr]
  have pos(i):0<R i i:=by rw [unit];norm_num
  have spec:spectrum (gram A) κ K:=gr.symm ▸ sp
  have gz:z=critical A false a:=(scatterRadius_smooth 1 (by decide) A R pos gc kp Kp spec ep eu ha).2
  have mk(w:List (Fin (p+1))):criticalMark w (R,a)=ddWord (factorBox A (fun _=>Iic (critical A false a))) w 0:=
    (mark_smooth_law 1 A R pos gc kp Kp spec ep eu ha w).2
  have gf:f=thresholdDensity A (critical A false a):=by simp only [f,fittedDensity,thresholdDensity,fun i=>mk [i]]
  have fp:0<f:=(density_smooth_law 1 A R pos gc kp Kp spec ep eu ha).2
  have Ht:H=fun i j=>ddWord (factorBox A (fun _=>Iic (critical A false a))) [i,j] 0:=by funext i j;exact mk _
  have jac(x:Ω)(j):populationJac R a (X x) j=((X x j)^2-1)*z/2+quantileInfluence H (Matrix.of R) f (X x):=by
    rw [gz,gf,Ht];exact row_jacobian R sy unit kp Kp sp ep eu ha (X x) j
  have eq:=price_rank_contraction μ X (fun x=>populationJac R a (X x)) H (Matrix.of R) z f m
    (critical_hessian_symmetric R sy unit kp Kp sp a) me ix im mom jac
  have mt(i j k):fittedThird Q i j k=m i j k:=by simp [Q,fittedThird,unit]
  have main:D=rawCubic Q+biasCubic Q:=by
    unfold D cumulantRank covarianceRank;change _+(∑i,∑j,H i j*rankCov μ X (fun x=>populationJac R a (X x)) i j)/2=_
    rw [eq];simp only [rawCubic,biasCubic,mt,show Q.1=(R,a) from rfl,cor,Matrix.of_apply];unfold H z f;ring
  change D=rawCubic Q+biasCubic Q ∧ D+f*quantCubic Q=biasCubic Q ∧ D+f*doubleCubic Q=0
  refine ⟨main,?_,?_⟩
  · change D+f*(-rawCubic Q/f)=_;rw [main];field_simp [fp.ne'];ring
  · change D+f*(-rawCubic Q/f-biasCubic Q/f)=_;rw [main];field_simp [fp.ne'];ring
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.fitted_rank_cancellation
