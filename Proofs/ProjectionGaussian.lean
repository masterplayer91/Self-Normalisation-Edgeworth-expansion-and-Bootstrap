import ProjectionWords
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments OperatorCylinder MeasureTheory Real Finset SignedProjection
open ShiftedInversion (freq)
open scoped BigOperators Matrix

def rowFactor {k p} (A:Matrix (Fin p) (Fin p) ℝ) (e:Fin k↪Fin p) (s:Vec k):Matrix (Fin k) (Fin p) ℝ:=
    fun i j=>s i*A (e i) j

theorem selectMul {k p} (A:Matrix (Fin p) (Fin p) ℝ) (e:Fin k↪Fin p) (s:Vec k) (x:Vec p):
    selectOriented e s (A.mulVec x)=(rowFactor A e s).mulVec x:=by
  funext i;simp [selectOriented,rowFactor,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem lowerGram {k p} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (e:Fin k↪Fin p) (s:Vec k)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j) :
    rowFactor A e s*(rowFactor A e s).transpose=correl (lowerLaw P e s):=by
  ext i j;rw [correlLower,←fac];simp only [Matrix.mul_apply,Matrix.transpose_apply,rowFactor,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro l _;ring

theorem existsLowerFactor {k p} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (e:Fin k↪Fin p) (s:Vec k)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j) :
    ∃C:Matrix (Fin k) (Fin k) ℝ,(∀i j,(∑l,C i l*C j l)=correl (lowerLaw P e s) i j) ∧
      rowFactor A e s*(rowFactor A e s).transpose=C*C.transpose:=by
  let D:=rowFactor A e s
  have ps:Matrix.PosSemidef (D*D.transpose):=by
    refine ⟨Matrix.isHermitian_mul_conjTranspose_self D,?_⟩
    intro z;change 0≤dotProduct z ((D*D.transpose).mulVec z)
    rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]
    exact Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
  have eq:ps.sqrt.transpose=ps.sqrt:=ps.posSemidef_sqrt.1
  have sq:ps.sqrt*ps.sqrt.transpose=D*D.transpose:=by rw [eq,ps.sqrt_mul_self]
  refine ⟨ps.sqrt,fun i j=>?_,sq.symm⟩
  exact congrFun (congrFun (sq.trans (lowerGram P A e s fac)) i) j

private theorem rectangularWave {p k} (A:Matrix (Fin k) (Fin p) ℝ) (t:Vec k) :
    (∫x,wave t (A.mulVec x) ∂freq p)=((Real.exp (-(dotProduct t ((A*A.transpose).mulVec t))/2):ℝ):ℂ):=by
  have d (x:Vec k):wave t x=Complex.exp (((dotProduct t x:ℝ):ℂ)*Complex.I):=by
    change Complex.exp (((dotProduct x t:ℝ):ℂ)*Complex.I)=_;rw [dotProduct_comm]
  simp_rw [d,Matrix.dotProduct_mulVec]
  have h:=ShiftedInversion.gaussian_kernel_fourier (Matrix.vecMul t A)
  change (∫x,Complex.exp (((dotProduct (Matrix.vecMul t A) x:ℝ):ℂ)*Complex.I) ∂freq p) =
      ((Real.exp (-(dotProduct (Matrix.vecMul t A) (Matrix.vecMul t A))/2):ℝ):ℂ) at h
  rw [h];congr 3
  rw [←Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose A t,Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]

theorem matchedGaussian {p k} (D:Matrix (Fin k) (Fin p) ℝ) (C:Matrix (Fin k) (Fin k) ℝ)
    (eq:D*D.transpose=C*C.transpose) (B:Set (Vec k)) (hB:MeasurableSet B):
    (freq p).real (D.mulVec ⁻¹' B)=(freq k).real (C.mulVec ⁻¹' B):=by
  have md:Measurable D.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  have mc:Measurable C.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  have h:=projected_mass_unique (freq p) (freq k) (fun _=>1) (fun _=>1) D.mulVec C.mulVec
    measurable_const measurable_const (integrable_const _) (integrable_const _) md mc
    (fun t=>by simpa [rectangularWave,eq]) B hB
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h

def lowerParam {p k} (e:Fin k↪Fin p)(s:Vec k)(v:Params p):Params k:=fun j=>signAt s j*v (slotMap e j)

theorem boundaryLower {p k} (A:Matrix (Fin p) (Fin p) ℝ) (C:Matrix (Fin k) (Fin k) ℝ)
    (e:Fin k↪Fin p) (s:Vec k) (eq:rowFactor A e s*(rowFactor A e s).transpose=C*C.transpose)
    (B:Set (Vec k)) (hB:MeasurableSet B) (v:Params p):
    gaussianBoundary A ((selectOriented e s) ⁻¹' B) v=gaussianBoundary C B (lowerParam e s v):=by
  let T:Vec k→Vec k:=fun x j=>(x j+lowerParam e s v (.inl j))/√(1+lowerParam e s v (.inr j))
  have mt:Measurable T:=by apply measurable_pi_lambda;intro i;dsimp only [T];fun_prop
  have h:=matchedGaussian (rowFactor A e s) C eq (T ⁻¹' B) (mt hB)
  change (freq p).real {g|selectOriented e s (fun j=>(A.mulVec g j+v (.inl j))/√(1+v (.inr j)))∈B}=
    (freq k).real {g|T (C.mulVec g)∈B}
  convert h using 2
  ext g;change _∈B ↔ T ((rowFactor A e s).mulVec g)∈B
  rw [←selectMul];suffices h:_=T (selectOriented e s (A.mulVec g)) from iff_of_eq (congrArg (fun x=>x∈B) h)
  funext j;simp [T,lowerParam,slotMap,signAt,selectOriented];ring

theorem sampleLower {p k} (P:RowLaw p)(e:Fin k↪Fin p)(s:Vec k)(hs:∀i,s i*s i=1)
    (n:ℕ)(B:Set (Vec k))(hB:MeasurableSet B):
    rectangleMass P n (selectOriented e s ⁻¹' B)=rectangleMass (lowerLaw P e s) n B:=by
  let L:=selectOriented e s
  let pr:Rows n p→Rows n k:=fun x i=>L (x i)
  have pf:MeasurePreserving L (P:Measure (Vec p)) (lowerLaw P e s:Measure (Vec k)):=⟨measurableOriented _ _,rfl⟩
  have mp:MeasurePreserving pr (Measure.pi (fun _:Fin n=>(P:Measure (Vec p))))
      (Measure.pi (fun _:Fin n=>(lowerLaw P e s:Measure (Vec k)))):=measurePreserving_pi _ _ (fun _=>pf)
  have msc:Measurable (fun x:Rows n k=>fun j=>component x j):=by
    apply measurable_pi_lambda;intro i;unfold component columnNorm;fun_prop
  have comm (x:Rows n p):L (fun j=>component x j)=(fun j=>component (pr x) j):=by
    funext i
    dsimp only [component,columnNorm,L,pr,selectOriented]
    simp only [mul_pow,show s i^2=1 by simpa [pow_two] using hs i,one_mul,←Finset.mul_sum,mul_div_assoc]
  have h:=mp.measure_preimage (msc hB).nullMeasurableSet
  unfold rectangleMass
  convert congrArg ENNReal.toReal h using 3
  ext x;change L (fun j=>component x j)∈B ↔ (fun j=>component (pr x) j)∈B;rw [comm]

end SelfNormalized.RowCoefficient
