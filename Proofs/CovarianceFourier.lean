import QuadraticRowLoads
import ProjectedContour
import WickEnvelope
open MeasureTheory ProbabilityTheory Real Complex Set Finset
open scoped Matrix BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion OperatorCylinder GaussianSymbols ProjectionDisk CutProjection

theorem covariance_transform {k Ω}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→V k)
    (R:Matrix (Fin k) (Fin k) ℝ)(xi:∀i j,Integrable (fun x=>X x i*X x j) μ)
    (cov:∀i j,(∫x,X x i*X x j ∂μ)=R i j)(a ξ:V k):
    (∫x,(contourLoad X a ξ x)^2 ∂μ)=∑i,∑j,contour a ξ i*contour a ξ j*(R i j:ℂ):=by
  let z:=contour a ξ
  let w:=fun (i j:Fin k) x=>z i*z j*((X x i*X x j:ℝ):ℂ)
  have pw(x):(contourLoad X a ξ x)^2=∑i,∑j,w i j x:=by
    dsimp only [contourLoad,w,z];rw [sq,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;push_cast;ring
  have iw(i j):Integrable (w i j) μ:=((xi i j).ofReal).const_mul _
  simp_rw [pw];rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>iw i j))]
  apply Finset.sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun j _=>iw i j)]
  apply Finset.sum_congr rfl;intro j _
  dsimp only [w,z];rw [integral_const_mul,integral_complex_ofReal,cov]

theorem gaussian_physical_transform {k}(A:Matrix (Fin k) (Fin k) ℝ)(a ξ:V k):
    transform (ProjectedSandwich.factorLaw A) (fun _=>1) id a ξ=symbolGen A (contour a ξ):=by
  let z:=contour a ξ
  let w:=fun l=>∑j,z j*(A j l:ℂ)
  have ww:=GaussianSymbols.wick_product (fun _:Fin k=>0) w
  have g:(∫x:V k,Complex.exp (∑j,w j*x j) ∂freq k)=Complex.exp ((∑j,(w j)^2)/2):=by simpa [wick,freq,GaussianSymbols.normal] using ww
  have eq(x:V k):(∑j,z j*((A*ᵥx) j:ℂ))=∑l,w l*(x l:ℂ):=by
    unfold Matrix.mulVec dotProduct;simp only [Complex.ofReal_sum,Complex.ofReal_mul,w,Finset.mul_sum,Finset.sum_mul,←mul_assoc];exact Finset.sum_comm
  rw [transform_as_laplace];simp only [ofReal_one,one_mul,id]
  rw [ProjectedSandwich.factorLaw,integral_map (show AEMeasurable A.mulVec (freq k) by apply Measurable.aemeasurable;unfold Matrix.mulVec dotProduct;fun_prop)
    (show AEStronglyMeasurable (fun x:V k=>Complex.exp (∑j,z j*(x j:ℂ))) _ by apply Continuous.aestronglyMeasurable;fun_prop)]
  simp only [eq];exact g

theorem source_reference {k Ω}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→V k)
    (A:Matrix (Fin k) (Fin k) ℝ)(xi:∀i j,Integrable (fun x=>X x i*X x j) μ)
    (cov:∀i j,(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j)
    {n:ℕ}(hn:0<n)(ξ:V k):
    let h:=(sqrt (n:ℝ))⁻¹
    let G:=(n:ℂ)*(∫x,(src X h ξ x)^2/2 ∂μ)
    Complex.exp G=transform (ProjectedSandwich.factorLaw A) (fun _=>1) id 1 ξ:=by
  intro h G
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have ns:(n:ℝ)*h^2=1:=by dsimp [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have complex_ns:(n:ℂ)*(h:ℂ)^2=1:=by exact_mod_cast ns
  rw [gaussian_physical_transform,gram_symbol _ _ (rfl : A*A.transpose=A*A.transpose),←covariance_transform μ X _ xi cov 1 ξ]
  apply congrArg Complex.exp;dsimp only [G,src];simp only [mul_pow]
  rw [integral_div,integral_const_mul];rw [←mul_div_assoc,←mul_assoc,complex_ns,one_mul]

theorem gaussian_contour_damping {k}(A:Matrix (Fin k) (Fin k) ℝ){κ K:ℝ}
    (ss:∀v:V k,κ*rowEnergy v≤GaussianOrthant.bil (A*A.transpose) v v ∧
      GaussianOrthant.bil (A*A.transpose) v v≤K*rowEnergy v)(ξ:V k):
    ‖transform (ProjectedSandwich.factorLaw A) (fun _=>1) id 1 ξ‖≤
      Real.exp (K*k/2)*Real.exp (-(κ/2)*rowEnergy ξ):=by
  have upper:GaussianOrthant.bil (A*A.transpose) (1:V k) 1≤K*k:=by simpa [rowEnergy] using (ss 1).2
  rw [gaussian_physical_transform];change ‖Complex.exp ((∑j,(whiteZ A 1 ξ j)^2)/2)‖≤_
  rw [white_gaussian_modulus A (A*A.transpose) rfl]
  apply mul_le_mul (Real.exp_le_exp.mpr (by linarith only [upper])) (Real.exp_le_exp.mpr (by linarith only [(ss ξ).1])) (Real.exp_pos _).le (Real.exp_pos _).le

#print axioms source_reference
#print axioms gaussian_contour_damping
end SelfNormalized.EmpiricalCube
