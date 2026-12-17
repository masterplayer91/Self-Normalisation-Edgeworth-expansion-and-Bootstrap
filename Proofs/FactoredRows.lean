import MixedChart
open Set MeasureTheory Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {Ω Λ E F:Type*}[MeasurableSpace Ω][MeasurableSpace Λ]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Taylor coefficients in the varying observations have finite expansions in
matched first or second moments. Either row may supply the moment match. -/
structure MatchedJet (μ:Measure Ω)(ν:Measure Λ)(H:Bool→Bool→Ω→Λ→ℝ) where
  m:ℕ
  v:Bool→Fin m→Ω→ℝ
  k:Bool→Fin m→Λ→ℝ
  basis:∀a b x y,H a b x y=∑i,v a i x*k b i y
  iv:∀a i, Integrable (v a i) μ
  ik:∀b i, Integrable (k b i) ν
  moments:∀i, (∫x,v true i x ∂μ)=(∫x,v false i x ∂μ) ∨
      (∫y,k true i y ∂ν)=(∫y,k false i y ∂ν)

theorem matchedJet_zero {μ:Measure Ω}{ν:Measure Λ}[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {H:Bool→Bool→Ω→Λ→ℝ}(j:MatchedJet μ ν H):
    Integrable (fun z:Ω×Λ=>fourDiff H z.1 z.2) (μ.prod ν) ∧
    (∫z:Ω×Λ,fourDiff H z.1 z.2 ∂μ.prod ν)=0 :=by
  have ij(a b):Integrable (fun z:Ω×Λ=>H a b z.1 z.2) (μ.prod ν):=by
    simp_rw [j.basis]
    exact integrable_finset_sum _ fun i _=>(j.iv a i).mul_prod (j.ik b i)
  have rep(a b):(∫ z:Ω×Λ,H a b z.1 z.2 ∂μ.prod ν)=∑i,(∫x,j.v a i x ∂μ)*(∫y,j.k b i y ∂ν):=by
    simp_rw [j.basis];rw [integral_finset_sum _ (fun i _=>(j.iv a i).mul_prod (j.ik b i))]
    apply Finset.sum_congr rfl;intro i _;exact integral_prod_mul _ _
  refine ⟨(((ij true true).sub (ij false true)).sub (ij true false)).add (ij false false),?_⟩
  dsimp only [fourDiff]
  have h₁:=integral_add (((ij true true).sub (ij false true)).sub (ij true false)) (ij false false)
  have h₂:=integral_sub ((ij true true).sub (ij false true)) (ij true false)
  have h₃:=integral_sub (ij true true) (ij false true)
  simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂ h₃
  rw [h₁,h₂,h₃];simp only [rep,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _
  rcases j.moments i with m|m <;> rw [m] <;> ring

def rowJet (g:F→ℝ)(p:Bool→Bool→Ω→Λ→E→F)(o:E)(u:Bool→Ω→E)(v:Bool→Λ→E)
  (a b:Bool)(x:Ω)(y:Λ):ℕ→ℕ→ℝ→ℝ→ℝ:=chartJet (g ∘ p a b x y) o (u a x) (v b y)

/-- Integrated order h⁶ for two C⁶-smoothed replacements, before summing over
row pairs. Each independent row supplies at most the chosen third-moment budget. -/
theorem weighted_two_row_bound (μ:Measure Ω)(ν:Measure Λ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (g:F→ℝ)(p:Bool→Bool→Ω→Λ→E→F)(o:E)(u:Bool→Ω→E)(v:Bool→Λ→E)
    (hg:ContDiff ℝ 6 g)(hp:∀a b x y,ContDiff ℝ 6 (p a b x y))
    {h C B:ℝ}(h0:0≤h)(C0:0≤C)
    (A:Ω→ℝ)(L:Λ→ℝ)(iA:Integrable A μ)(iL:Integrable L ν)
    (a0:∀x,0≤A x)(l0:∀y,0≤L y)
    (hu:∀a x,‖u a x‖^3≤h^3*A x)(hv:∀b y,‖v b y‖^3≤h^3*L y)
    (gB:∀a b x y t, t∈Icc (0:ℝ) 1 → ∀s∈Icc (0:ℝ) 1,∀i≤6,
      ‖iteratedFDeriv ℝ i g (p a b x y (o+t • u a x+s • v b y))‖≤C)
    (pB:∀a b x y t,t∈Icc (0:ℝ) 1 → ∀s∈Icc (0:ℝ) 1,∀ i : ℕ, (1 ≤ i) → (i ≤ 6) →
      ‖iteratedFDeriv ℝ i (p a b x y) (o+t • u a x+s • v b y)‖≤B^i)
    (jets:∀P∈({polyX,polyY,mixedPoly}:Finset ((ℕ→ℕ→ℝ→ℝ→ℝ)→ℝ)),
       MatchedJet μ ν (fun a b x y=>P (rowJet g p o u v a b x y)))
    (me:AEStronglyMeasurable (fun z:Ω×Λ=>fourDiff (fun a b x y=>tensorRem (rowJet g p o u v a b x y)) z.1 z.2) (μ.prod ν)):
    |∫z:Ω×Λ,fourDiff (fun a b x y=>g (p a b x y (o+u a x+v b y))) z.1 z.2 ∂μ.prod ν| ≤
      (2880*C*B^6)*h^6*(∫x,A x ∂μ)*(∫y,L y ∂ν):=by
  let D:=rowJet g p o u v
  have reg(a b x y):=chartJet_regular (g ∘ p a b x y) (hg.comp (hp a b x y)) o (u a x) (v b y)
  have m(a b x y t)(ht:t∈Icc (0:ℝ) 1)(s)(hs:s∈Icc (0:ℝ) 1):
      |D a b x y 3 3 t s|≤(720*C*B^6*h^6)*A x*L y:=by
    change |chartJet _ _ _ _ 3 3 _ _|≤_
    rw [chartJet_33 _ (hg.comp (hp a b x y))]
    refine (mixed_six_comp g (p a b x y) hg (hp a b x y) _ _ _
      (gB a b x y t ht s hs) (pB a b x y t ht s hs)).trans ?_
    calc _ ≤ (720*C*B^6)*((h^3*A x)*(h^3*L y)):=by
             exact mul_le_mul_of_nonneg_left (mul_le_mul (hu a x) (hv b y) (by positivity) (mul_nonneg (pow_nonneg h0 _) (a0 _))) (by positivity)
         _ = _:=by ring
  have gr:=integrated_tensor_remainder μ ν D A L iA iL (C:=720*C*B^6*h^6) (by positivity) a0 l0
    (fun a b x y i hi j hj t _ s _=>(reg a b x y).1 i hi j hj t s)
    (fun a b x y j hj t _ s _=>(reg a b x y).2 j hj t s) m
    (fun P hP=>matchedJet_zero (jets P hP)) me
  dsimp only [D,rowJet,chartJet,List.replicate_zero,List.nil_append,wordD,Function.comp_apply] at gr
  simpa only [one_smul,show 4*(720*C*B^6*h^6)=(2880*C*B^6)*h^6 by ring] using gr
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.weighted_two_row_bound
