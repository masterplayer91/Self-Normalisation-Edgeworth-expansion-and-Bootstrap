import LinearOrthantEndpoint
import PopulationMatchedRows
open MeasureTheory Set Finset Real
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification SignedProjection ProjectedSandwich ShiftedInversion

private theorem matrix_meas {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ):Measurable A.mulVec := by
  unfold Matrix.mulVec dotProduct; fun_prop

private theorem normal_phase {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(t:Vec p)(h:ℝ):
    (∫z,SignedProjection.wave t (h • A.mulVec z) ∂freq p)=
      (Real.exp (-(h^2*dotProduct (Matrix.vecMul t A) (Matrix.vecMul t A))/2):ℂ) := by
  let u:= Matrix.vecMul t A
  have eq (z:Vec p):pair (h • A.mulVec z) t=dotProduct (h • u) z := by
    change dotProduct (h • A.mulVec z) t=_
    rw [smul_dotProduct,dotProduct_comm (A.mulVec z),Matrix.dotProduct_mulVec,smul_dotProduct]
  have g:=gaussian_kernel_fourier (h • u)
  change (∫z,Complex.exp (((dotProduct (h • u) z:ℝ):ℂ)*Complex.I) ∂freq p)=
    ((Real.exp (-dotProduct (h • u) (h • u)/2):ℝ):ℂ) at g
  simp only [SignedProjection.wave,eq]
  rw [g,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  congr 2;dsimp only [u];ring

/-- Exact Gaussian aggregation for every sample size, including a
singular joint Gaussian law. The equality holds for the entire Borel law. -/
theorem gaussian_sums_exact {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)
    (n:ℕ)(h:ℝ)(scale:(n:ℝ)*h^2=1) :
    sums ((freq p).map (fun z=>h • A.mulVec z)) n=factorLaw A := by
  let γ:=freq p
  let f:=fun z:Vec p=>h • A.mulVec z
  let ν:=Measure.pi (fun _:Fin n=>γ)
  let X:=fun z:Fin n→Vec p=>∑i,f (z i)
  have mf:Measurable f:=(matrix_meas A).const_smul h
  have mx:Measurable X:=Finset.measurable_sum _ (fun i _=>mf.comp (measurable_pi_apply i))
  have agg: sums (γ.map f) n = ν.map X := by
    have law:=measurePreserving_pi (fun _:Fin n=>γ) (fun _=>γ.map f) (fun _=> (⟨mf,rfl⟩:MeasurePreserving f γ (γ.map f)))
    have sm:Measurable (fun z:Fin n→Vec p=>∑i,z i):=by fun_prop
    unfold sums;rw [←law.map_eq,Measure.map_map sm law.measurable];rfl
  change sums (γ.map f) n = factorLaw A
  rw [agg]
  have ident (t:Vec p):(∫z,SignedProjection.wave t (X z) ∂ν)=∫z,SignedProjection.wave t (A.mulVec z) ∂γ:=by
    have lin (z:Fin n→Vec p):pair (X z) t=∑i,pair (f (z i)) t:=by
      change dotProduct (∑i,f (z i)) t=∑i,dotProduct (f (z i)) t
      unfold dotProduct
      simp only [Finset.sum_apply,Finset.sum_mul]
      exact Finset.sum_comm
    have prod:=Cramer.independent_phases (fun _:Fin n=>γ) (fun _ z=>pair (f z) t)
    change (∫z,Complex.exp (((∑i,pair (f (z i)) t:ℝ):ℂ)*Complex.I) ∂ν)=
      ∏_ : Fin n,(∫z,SignedProjection.wave t (f z) ∂γ) at prod
    have one:=normal_phase A t 1
    simp only [one_smul,one_pow,one_mul] at one
    change (∫z,SignedProjection.wave t (X z) ∂ν)=∫z,SignedProjection.wave t (A.mulVec z) ∂freq p
    rw [one]
    simp only [SignedProjection.wave,lin];rw [prod]
    change (∏_ : Fin n,(∫z,SignedProjection.wave t (h • A.mulVec z) ∂freq p))=_
    rw [normal_phase]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Complex.ofReal_pow,←Real.exp_nat_mul]
    congr 2
    linear_combination -(dotProduct (Matrix.vecMul t A) (Matrix.vecMul t A))/2 * scale
  have both (S:Set (Vec p))(ms:MeasurableSet S):
      (ν.map X).real S=(factorLaw A).real S:=by
    rw [map_measureReal_apply mx ms,factorLaw,map_measureReal_apply (matrix_meas A) ms]
    have eq:=projected_mass_unique ν γ (fun _=>1) (fun _=>1) X A.mulVec
      measurable_const measurable_const (integrable_const _) (integrable_const _) mx (matrix_meas A)
      (by simpa using ident) S ms
    simpa only [setIntegral_const,smul_eq_mul,mul_one,γ] using eq
  ext S ms
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (both S ms)
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.gaussian_sums_exact
