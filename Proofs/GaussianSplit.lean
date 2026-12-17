import OrderedDerivatives

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open ShiftedInversion (freq)
open SignedProjection (wave pair)

private theorem matrix_meas {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) : Measurable A.mulVec := by
  unfold Matrix.mulVec dotProduct;fun_prop

private theorem wave_id {p:ℕ} (t x:Fin p→ℝ) : wave t x=Complex.exp (((dotProduct t x:ℝ):ℂ)*Complex.I) := by
  change Complex.exp (((dotProduct x t:ℝ):ℂ)*Complex.I)=_
  rw [dotProduct_comm]

private theorem factor_wave {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (t:Fin p→ℝ) :
    (∫x,wave t (A.mulVec x) ∂freq p)=((exp (-(dotProduct t ((A*A.transpose).mulVec t))/2):ℝ):ℂ) := by
  simp_rw [wave_id,Matrix.dotProduct_mulVec]
  have h:= ShiftedInversion.gaussian_kernel_fourier (Matrix.vecMul t A)
  change (∫x,Complex.exp (((dotProduct (Matrix.vecMul t A) x:ℝ):ℂ)*Complex.I) ∂freq p) =
      ((exp (-(dotProduct (Matrix.vecMul t A) (Matrix.vecMul t A))/2):ℝ):ℂ) at h
  rw [h]
  congr 3
  rw [←Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose A t,Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]

private theorem scaled_wave {p:ℕ} (σ:ℝ) (t:Fin p→ℝ) :
    (∫x,wave t (σ • x) ∂freq p)=((exp (-(σ^2*dotProduct t t)/2):ℝ):ℂ) := by
  have H:= ShiftedInversion.gaussian_kernel_fourier (σ • t)
  change (∫x,Complex.exp (((dotProduct (σ • t) x:ℝ):ℂ)*Complex.I) ∂freq p) =
    ((exp (-(dotProduct (σ • t) (σ • t))/2):ℝ):ℂ) at H
  simp_rw [wave_id,dotProduct_smul,smul_eq_mul]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul] at H
  rw [H]; congr 3;ring

private theorem wave_add {p:ℕ} (t x y:Fin p→ℝ) : wave t (x+y)=wave t x*wave t y := by
  simp only [wave_id,dotProduct_add,Complex.ofReal_add,add_mul,Complex.exp_add]

/-- Equality of the original factor law and a convolution split. This is a
statement for arbitrary Borel regions and arbitrary Gram factors. -/
theorem gaussian_factor_split {p:ℕ} (A C:Matrix (Fin p) (Fin p) ℝ) (σ:ℝ)
    (decomp: A*A.transpose=C*C.transpose+Matrix.diagonal (fun _=>σ^2))
    (S:Set (Fin p→ℝ)) (hs:MeasurableSet S) :
    (freq p).real (A.mulVec ⁻¹' S)=((freq p).prod (freq p)).real
      ((fun z:(Fin p→ℝ)×(Fin p→ℝ)=>C.mulVec z.1 +σ • z.2) ⁻¹' S) := by
  let X:((Fin p→ℝ)×(Fin p→ℝ))→(Fin p→ℝ):=fun z=>C.mulVec z.1+σ • z.2
  have mx:Measurable X := ((matrix_meas C).comp measurable_fst).add (measurable_const.smul measurable_snd)
  have cf (t:Fin p→ℝ) : (∫x,wave t (A.mulVec x) ∂freq p)=(∫y,wave t (X y) ∂(freq p).prod (freq p)) := by
    simp only [X,wave_add]
    rw [integral_prod_mul (fun x=>wave t (C.mulVec x)) (fun x=>wave t (σ • x)),factor_wave,factor_wave,scaled_wave,←Complex.ofReal_mul,←exp_add]
    congr 2
    rw [decomp,Matrix.add_mulVec,dotProduct_add]
    have dg : (Matrix.diagonal (fun _:Fin p=>σ^2)).mulVec t=σ^2 • t := by
      funext i;simp [Matrix.mulVec_diagonal]
    rw [dg,dotProduct_smul,smul_eq_mul];ring
  have H:=SignedProjection.projected_mass_unique (freq p) ((freq p).prod (freq p))
    (fun _=>1) (fun _=>1) A.mulVec X measurable_const measurable_const (integrable_const _) (integrable_const _)
    (matrix_meas A) mx (by simpa using cf) S hs
  simpa only [setIntegral_const,smul_eq_mul,mul_one,X] using H

private theorem conditional_box {p:ℕ} (σ:ℝ) (hs:0<σ) (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i))
    (y u:Fin p→ℝ) :
    (freq p).real {x|∀i,y i+σ*x i+u i∈I i} =
     ∏i,gMass ((fun z:ℝ=>σ*z) ⁻¹' I i) (y i/σ+u i/σ) := by
  let J (i:Fin p):Set ℝ:=(fun z:ℝ=>σ*z) ⁻¹' I i
  have hj (i:Fin p):MeasurableSet (J i):=(measurable_const.mul measurable_id) (hi i)
  have id : {x:Fin p→ℝ|∀i,y i+σ*x i+u i∈I i}=
      Set.univ.pi (fun i=>back (y i/σ+u i/σ) (J i)) := by
    ext x
    simp only [mem_setOf_eq,mem_univ_pi,back,J,mem_preimage]
    apply forall_congr';intro i
    rw [show σ*(x i+(y i/σ+u i/σ))=y i+σ*x i+u i by field_simp;ring]
  rw [id,measureReal_def,ShiftedInversion.freq,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl;intro i _
  simpa [gMass,J] using gaussian_shift (hj i) (y i/σ+u i/σ) 0

def factorBox {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (I:Fin p→Set ℝ) (u:Fin p→ℝ) :=
  (freq p).real {x|∀i,A.mulVec x i+u i∈I i}

/-- Identification of the actual correlated rectangle probability with the
Gaussian mixture in the derivative estimate, including the scaling of all
location directions. -/
theorem factorBox_as_mixture {p:ℕ} (A C:Matrix (Fin p) (Fin p) ℝ) {σ:ℝ} (hs:0<σ)
    (decomp:A*A.transpose=C*C.transpose+Matrix.diagonal (fun _=>σ^2)) (I:Fin p→Set ℝ)
    (hi:∀i,MeasurableSet (I i)) (u:Fin p→ℝ) :
    factorBox A I u=mixtureBox (freq p) (fun i=>(fun z:ℝ=>σ*z) ⁻¹' I i)
      (fun i y=>C.mulVec y i/σ) (fun i=>u i/σ) := by
  let S:Set (Fin p→ℝ):={x|∀i,x i+u i∈I i}
  have hsS:MeasurableSet S:=MeasurableSet.iInter (fun i=>((measurable_pi_apply i).add_const (u i)) (hi i)) |>.congr (by ext;simp [S])
  let E:Set ((Fin p→ℝ)×(Fin p→ℝ)) := (fun z=> C.mulVec z.1+σ • z.2) ⁻¹' S
  have me : MeasurableSet E:=(((matrix_meas C).comp measurable_fst).add (measurable_const.smul measurable_snd)) hsS
  have h:=gaussian_factor_split A C σ decomp S hsS
  change factorBox A I u=((freq p).prod (freq p)).real E at h
  rw [h,measureReal_def,Measure.prod_apply me,←integral_toReal (measurable_measure_prodMk_left me).aemeasurable
    (ae_of_all _ fun y=>measure_lt_top _ _)]
  apply integral_congr_ae;apply ae_of_all;intro y
  change (freq p).real {x|∀i,C.mulVec y i+σ*x i+u i∈I i} = _
  exact conditional_box σ hs I hi _ u

end SelfNormalized.GrowingGaussian
