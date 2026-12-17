import TensorTaylor
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped BigOperators
noncomputable section
open scoped Classical
namespace SelfNormalized.EmpiricalCalibration
variable {Ω Λ:Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]

def fourDiff (H:Bool→Bool→Ω→Λ→ℝ)(x:Ω)(y:Λ):ℝ :=
  H true true x y-H false true x y-H true false x y+H false false x y

def polyX (D:ℕ→ℕ→ℝ→ℝ→ℝ):ℝ:=D 0 0 0 1+D 1 0 0 1+D 2 0 0 1/2
def polyY (D:ℕ→ℕ→ℝ→ℝ→ℝ):ℝ:=D 0 0 1 0+D 0 1 1 0+D 0 2 1 0/2
def mixedPoly (D:ℕ→ℕ→ℝ→ℝ→ℝ):ℝ:=
  (D 0 0 0 0 + D 0 1 0 0 + D 0 2 0 0/2)+
  (D 1 0 0 0 + D 1 1 0 0 + D 1 2 0 0/2)+
  (D 2 0 0 0 + D 2 1 0 0 + D 2 2 0 0/2)/2

theorem poly_decompose (D:ℕ→ℕ→ℝ→ℝ→ℝ):
    D 0 0 1 1 = tensorRem D + polyX D + polyY D - mixedPoly D:=by
  unfold tensorRem yRem polyX polyY mixedPoly;ring

/-- A row-matched low-degree polynomial has vanishing signed expectation
against the product of the two differences. Its coefficients can depend on
every aspect of the other independent observation. -/
theorem mixed_jet_integral {m:ℕ}(μ:Measure Ω)(ν:Measure Λ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (v:Bool→Fin m→Ω→ℝ)(k:Bool→Fin m→Λ→ℝ)
    (iv:∀a i, Integrable (v a i) μ)(ik:∀b i,Integrable (k b i) ν)
    (matchRow:∀i,∫x,v true i x ∂μ=∫x,v false i x ∂μ):
    let P:=fun a b x y=>∑i,v a i x*k b i y
    Integrable (fun z:Ω×Λ=>fourDiff P z.1 z.2) (μ.prod ν) ∧
    (∫z:Ω×Λ,fourDiff P z.1 z.2 ∂μ.prod ν)=0 :=by
  intro P
  have ij(a b):Integrable (fun z:Ω×Λ=>P a b z.1 z.2) (μ.prod ν):=
    integrable_finset_sum _ fun i _=>(iv a i).mul_prod (ik b i)
  have rep(a b):(∫ z:Ω×Λ,P a b z.1 z.2 ∂μ.prod ν)=∑i,(∫x,v a i x ∂μ)*(∫y,k b i y ∂ν):=by
    dsimp [P];rw [integral_finset_sum _ (fun i _=>(iv a i).mul_prod (ik b i))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_prod_mul _ _
  refine ⟨(((ij true true).sub (ij false true)).sub (ij true false)).add (ij false false),?_⟩
  dsimp only [fourDiff]
  have h₁:=integral_add (((ij true true).sub (ij false true)).sub (ij true false)) (ij false false)
  have h₂:=integral_sub ((ij true true).sub (ij false true)) (ij true false)
  have h₃:=integral_sub (ij true true) (ij false true)
  simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp only [rep,matchRow];ring

/-- The actual signed two-row integral. Each of four experiments is evaluated
on independent row factors drawn from μ and ν, with either of the row types
selected inside its kernel, exactly as in the Lindeberg difference. -/
theorem integrated_tensor_remainder (μ:Measure Ω)(ν:Measure Λ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (D:Bool→Bool→Ω→Λ→ℕ→ℕ→ℝ→ℝ→ℝ)
    (A:Ω→ℝ)(B:Λ→ℝ)(iA:Integrable A μ)(iB:Integrable B ν)
    {C:ℝ}(C0:0≤C)(a0:∀x,0≤A x)(b0:∀y,0≤B y)
    (dx:∀a b x y i, i<3 → ∀j≤2,∀t∈Icc (0:ℝ) 1,∀s∈Icc (0:ℝ) 1,
      HasDerivAt (fun r=>D a b x y i j r s) (D a b x y (i+1) j t s) t)
    (dy:∀a b x y j,j<3 → ∀t∈Icc (0:ℝ) 1,∀s∈Icc (0:ℝ) 1,
      HasDerivAt (D a b x y 3 j t) (D a b x y 3 (j+1) t s) s)
    (bd:∀a b x y t, t∈Icc (0:ℝ) 1 → ∀s∈Icc (0:ℝ) 1,|D a b x y 3 3 t s|≤C*A x*B y)
    (cancel:∀P∈({polyX,polyY,mixedPoly}:Finset ((ℕ→ℕ→ℝ→ℝ→ℝ)→ℝ)),
      let f:=fun z:Ω×Λ=>fourDiff (fun a b x y=>P (D a b x y)) z.1 z.2
      Integrable f (μ.prod ν) ∧ ∫z,f z ∂μ.prod ν=0)
    (me:AEStronglyMeasurable (fun z:Ω×Λ=>fourDiff (fun a b x y=>tensorRem (D a b x y)) z.1 z.2) (μ.prod ν)):
    |∫z:Ω×Λ,fourDiff (fun a b x y=>D a b x y 0 0 1 1) z.1 z.2 ∂μ.prod ν|≤
      4*C*(∫x,A x ∂μ)*(∫y,B y ∂ν) :=by
  classical
  let tr(P:(ℕ→ℕ→ℝ→ℝ→ℝ)→ℝ)(z:Ω×Λ):=fourDiff (fun a b x y=>P (D a b x y)) z.1 z.2
  have ik:Integrable (fun z:Ω×Λ=>(4*C)*(A z.1*B z.2)) (μ.prod ν):=(iA.mul_prod iB).const_mul _
  have rb(z:Ω×Λ):‖tr tensorRem z‖≤4*C*(A z.1*B z.2):=by
    have h(a b): |tensorRem (D a b z.1 z.2)|≤C*A z.1*B z.2:=
      tensor_taylor _ (mul_nonneg (mul_nonneg C0 (a0 _)) (b0 _)) (dx a b z.1 z.2) (dy a b z.1 z.2) (bd a b z.1 z.2)
    obtain ⟨a1,a2⟩:=abs_le.mp (h true true)
    obtain ⟨b1,b2⟩:=abs_le.mp (h false true)
    obtain ⟨c1,c2⟩:=abs_le.mp (h true false)
    obtain ⟨d1,d2⟩:=abs_le.mp (h false false)
    rw [Real.norm_eq_abs]
    dsimp only [tr,fourDiff]
    apply abs_le.mpr;constructor <;> nlinarith only [a1,a2,b1,b2,c1,c2,d1,d2]
  have ir:Integrable (tr tensorRem) (μ.prod ν):=ik.mono' me (Filter.Eventually.of_forall rb)
  have eq:(fun z:Ω×Λ=>fourDiff (fun a b x y=>D a b x y 0 0 1 1) z.1 z.2)=fun z=>tr tensorRem z+tr polyX z+tr polyY z-tr mixedPoly z:=by
    funext z;dsimp only [tr,fourDiff]
    rw [poly_decompose (D true true z.1 z.2),poly_decompose (D false true z.1 z.2),poly_decompose (D true false z.1 z.2),poly_decompose (D false false z.1 z.2)]
    ring
  obtain ⟨fx,zx⟩:=cancel polyX (by simp)
  obtain ⟨fy,zy⟩:=cancel polyY (by simp)
  obtain ⟨fm,zm⟩:=cancel mixedPoly (by simp)
  change Integrable (tr polyX) _ at fx
  change Integrable (tr polyY) _ at fy
  change Integrable (tr mixedPoly) _ at fm
  change (∫z,tr polyX z ∂μ.prod ν)=0 at zx
  change (∫z,tr polyY z ∂μ.prod ν)=0 at zy
  change (∫z,tr mixedPoly z ∂μ.prod ν)=0 at zm
  have h₁:=integral_sub ((ir.add fx).add fy) fm
  have h₂:=integral_add (ir.add fx) fy
  have h₃:=integral_add ir fx
  simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂ h₃
  rw [eq,h₁,h₂,h₃,zx,zy,zm]
  simp only [add_zero, sub_zero]
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ik (Filter.Eventually.of_forall rb)).trans_eq
  rw [integral_const_mul,integral_prod_mul];ring
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.integrated_tensor_remainder
