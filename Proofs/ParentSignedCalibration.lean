import SixthContractionBound
import FittedResponseParity
import FittedCubeProbability
import OrdinaryStandardFitted
import PopulationMatchedRows
open MeasureTheory Finset Real Set Filter Matrix
open scoped ContDiff BigOperators Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalGaussian EmpiricalCube CubeTensorMoments EmpiricalCalibration OrdinaryCLT EmpiricalRankEvents

/-- Exact identification of the scaled real/Gaussian row responses, with the
remaining missing-diagonal cost explicitly controlled by a single parent sixth
moment. The spectral factor and its precision are built from the row law. -/
theorem primitive_response {p n:ℕ}[NeZero n]{κ K η a M:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)
    (central:a∈Icc η (1-η))(P:RowLaw (p+1))(std:standardRows P)(mom:momentBound P 6 M)(spec:spectralBounds P κ K):
    ∃A H:Mat (p+1), A*A.transpose=Matrix.of (correl P) ∧ H*(A*A.transpose)=1 ∧
    ∀(k:Fourth (p+1))(g:Paired (p+1)),(∀c,ContDiff ℝ 6 (fun S=>k S c))→
    (∀c d,ContDiff ℝ 6 (fun S=>g S c d))→∀(c h:ℝ),(n:ℝ)*h^2=1→∀(Z Z':Vec (p+1)→Vec (p+1)),
    let μ:Measure (Vec (p+1)):=P
    let R:Entries (p+1):=correl P
    let J:=c+lin (k R) (moment P 4)+CubeTensorMoments.bil (g R) (moment P 3) (moment P 3)
    |h^2*c + n*h^4*(∫x,signed4 A H k g a x (Z x) ∂μ)
      + (n.choose 2:ℝ)*h^6*(∫w:Vec (p+1)×Vec (p+1),signed33 A H k g a w.1 w.2 (Z w.1) (Z' w.2) ∂μ.prod μ)
      -J/(n:ℝ)| ≤ (∑i,∑j,|g R i j|)*((p+1:ℕ)*M)/(n:ℝ)^2:=by
  obtain ⟨A,fac⟩:=population_factor P kp.le spec
  let R:=A*A.transpose
  have diag(i:Fin (p+1)):R i i=1:=by change (A*A.transpose) i i=1;rw [fac];exact (std i).2
  have sp:EmpiricalGaussian.spectrum R κ K:=by
    intro x;change κ*OperatorCylinder.qsize x≤GaussianOrthant.bil (A*A.transpose) x x ∧ GaussianOrthant.bil (A*A.transpose) x x≤K*OperatorCylinder.qsize x
    rw [fac];simpa only [OperatorCylinder.qsize,GaussianOrthant.bil,mul_assoc] using spec x
  have sy(i j:Fin (p+1)):R i j=R j i:=by simp [R,Matrix.mul_apply,mul_comm]
  obtain ⟨iv,_,_,_⟩:=GaussianOrthant.covariance_precision_bounds R sy kp Kp (fun x=>(sp x).1) (fun x=>(sp x).2)
  refine ⟨A,R⁻¹,fac,iv,?_⟩
  intro k g sk sg c h scale Z Z' μ R' J
  have res:=integrated_signed_response A R⁻¹ k g a diag iv kp Kp (half_pos ep)
    (lt_of_lt_of_le (half_lt_self ep) central.1) (lt_of_le_of_lt central.2 (by linarith)) sp sk sg P mom Z Z' c h scale
  dsimp only at res
  rw [fac] at res
  change |h^2*c + n*h^4*(∫x,signed4 A R⁻¹ k g a x (Z x) ∂μ)
      + (n.choose 2:ℝ)*h^6*(∫w:Vec (p+1)×Vec (p+1),signed33 A R⁻¹ k g a w.1 w.2 (Z w.1) (Z' w.2) ∂μ.prod μ)
      -(c+lin (k R') (moment P 4)+CubeTensorMoments.bil (g R') (moment P 3) (moment P 3))/(n:ℝ)| ≤ _
  rw [res,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (cubic_contraction_abs P mom (g R')) (sq_nonneg _)

theorem standardized_atom_eq {m p:ℕ}[NeZero m](x:Rows m p)(d:Vec p):
    atomParent (fun i=>units d (centered x i))=standardizedFitted x d:=by
  apply Subtype.ext
  change ((PMF.uniformOfFintype (Fin m)).map _).toMeasure=(PMF.uniformOfFintype (Fin m)).toMeasure.map _
  exact (PMF.toMeasure_map _ _ (measurable_of_finite _)).symm

/-- No deterministic bound on the resampled parent's sixth moment is required
to apply the row-coefficient estimate at that level. -/
theorem regular_parent_inputs {m p:ℕ}[NeZero m](x:Rows m p)(vp:∀j,0 < inSample x j j):
    let d:=varianceScale x
    let P:=standardizedFitted x d
    standardRows P ∧ momentBound P 6 (∑j:Fin p, (∑i,|d j*centered x i j|^6)/(m:ℝ)):=by
  intro d P
  refine ⟨standardizedFitted_std x vp,?_⟩
  change momentBound (standardizedFitted x d) 6 _
  rw [←standardized_atom_eq];exact atom_sixth _
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.primitive_response
#print axioms SelfNormalized.CubeDensityChart.regular_parent_inputs
