import FixedPhysicalBands
import FixedTangentCoupling

noncomputable section
namespace SelfNormalized.FixedDimension
open MeasureTheory ProbabilityTheory Real Filter Finset
open EndpointVariance Specification Experiments CutProjection ProjectionDisk ShiftedInversion
open scoped BigOperators Topology

def tangentSample {n p:ℕ} (τ r:ℝ)(t:Vec p)(x:Rows n p):Vec p:=fun j=>∑i,tangentVector (fun _=>τ) t r (x i) j

def tangentLaw {p:ℕ} (n:ℕ)(P:RowLaw p)(τ r:ℝ)(t:Vec p):Measure (Vec p):=
    (Measure.pi fun _:Fin n=>(P:Measure (Vec p))).map (tangentSample τ r t)

theorem tangentSample_meas {n p:ℕ} (τ r:ℝ)(t:Vec p):Measurable (tangentSample (n:=n) τ r t):=by
  apply measurable_pi_lambda;intro j
  apply Finset.measurable_sum;intro i _
  have f:Measurable (fun x:Rows n p=>x i j):=(measurable_pi_apply j).comp (measurable_pi_apply i)
  have u:Measurable (fun x:Rows n p=>truncate τ (x i j)):=f.ite (measurableSet_le f.abs measurable_const) measurable_const
  unfold tangentVector;fun_prop

instance tangent_probability {p:ℕ} (n:ℕ)(P:RowLaw p)(τ r:ℝ)(t:Vec p):IsProbabilityMeasure (tangentLaw n P τ r t):=by
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  haveI:IsProbabilityMeasure (Measure.pi fun _:Fin n=>(P:Measure (Vec p))):=Measure.pi.instIsProbabilityMeasure _
  exact isProbabilityMeasure_map (tangentSample_meas _ _ _).aemeasurable

private theorem real_row {p:ℕ} (τ r:ℝ)(t:Vec p)(x:Vec p):
    (∑j,tangentVector (fun _=>τ) t r x j)=cutPhase univ τ (fun _=>r) (fun j=> -(r^2)*t j/2) x:=by
  apply Finset.sum_congr rfl;intro j _;simp only [tangentVector];ring

theorem tangent_exponential {p:ℕ} (n:ℕ)(P:RowLaw p)(τ r:ℝ)(tp:0≤τ)(t:Vec p):
    Integrable (fun x=>exp (ShiftedInversion.dot 1 x)) (tangentLaw n P τ r t):=by
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have f:Measurable (fun x:Vec p=>exp (ShiftedInversion.dot 1 x)):=by unfold ShiftedInversion.dot;fun_prop
  apply (integrable_map_measure f.aestronglyMeasurable (tangentSample_meas _ _ _).aemeasurable).mpr
  let E:=exponentBound univ τ (fun _:Fin p=>r) (fun j=> -(r^2)*t j/2)
  apply (integrable_const (exp (n*E))).mono' ((f.comp (tangentSample_meas _ _ _)).aestronglyMeasurable)
  apply ae_of_all;intro x
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  simp only [ShiftedInversion.dot,Pi.one_apply,one_mul,tangentSample]
  rw [Finset.sum_comm]
  have bd(i:Fin n): (∑j,tangentVector (fun _=>τ) t r (x i) j)≤E:=
    (real_row τ r t (x i)) ▸ ((le_abs_self _).trans (cutPhase_bounded univ tp _ _ (x i)))
  simpa using sum_le_sum (s:=univ) (fun i _=>bd i)

theorem tangent_transform {p:ℕ} (n:ℕ)(P:RowLaw p)(τ r:ℝ)(t ξ:Vec p):
    transform (tangentLaw n P τ r t) (fun _=>1) id 1 ξ=tangentTransform n P τ r t ξ:=by
  let μ:Measure (Vec p):=P
  haveI:IsProbabilityMeasure μ:=P.2
  let law:=Measure.pi fun _:Fin n=>μ
  let z:=contour (1:Vec p) ξ
  let s:=tangentSample (n:=n) τ r t
  let wave:=fun y:Vec p=>Complex.exp (∑j,z j*(y j:ℂ))
  have fm:Measurable wave:=(Finset.measurable_sum _ (fun j _=>(Complex.measurable_ofReal.comp (measurable_pi_apply j)).const_mul (z j))).cexp
  rw [transform_as_laplace];simp only [Complex.ofReal_one,one_mul,id_eq]
  change (∫y,wave y ∂law.map s)=_
  rw [integral_map (tangentSample_meas _ _ _).aemeasurable fm.aestronglyMeasurable]
  let row:=fun y:Vec p=>Complex.exp (tangent univ τ r t z y)
  have eq(x:Rows n p): wave (s x)=∏i,row (x i):=by
    dsimp only [wave,s,tangentSample,row];rw [←Complex.exp_sum]
    apply congrArg Complex.exp
    simp only [Complex.ofReal_sum,Finset.mul_sum];rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    unfold tangentVector;push_cast;ring
  letI mSpace (_:Fin n):MeasureSpace (Vec p):=⟨μ⟩
  letI : ∀i:Fin n,SigmaFinite (@volume _ (mSpace i)):=fun _=>inferInstanceAs (SigmaFinite μ)
  let prod:= @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>Vec p) (fun _=>row) mSpace _
  change (∫x,∏i,row (x i) ∂law)=∏ _ : Fin n,∫y,row y ∂μ at prod
  change (∫x,wave (s x) ∂law)=_
  simp_rw [eq];rw [prod,Finset.prod_const,card_univ,Fintype.card_fin]
  rfl
end SelfNormalized.FixedDimension
