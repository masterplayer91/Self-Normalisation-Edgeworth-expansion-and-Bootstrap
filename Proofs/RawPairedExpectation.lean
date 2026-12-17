import RawCubicOperator
import RawFactorWick
import PopulationMatchedRows
open MeasureTheory Finset Real Matrix
open scoped BigOperators ContDiff Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments EmpiricalCalibration RowCoefficient
theorem cubic_second_expectation {p Ω Ξ}[MeasurableSpace Ω][MeasurableSpace Ξ](μ:Measure Ω)(ν:Measure Ξ)
    [IsProbabilityMeasure μ][IsProbabilityMeasure ν](X S:Ω→Vec p)(Y T:Ξ→Vec p)
    (hX:∀q,Integrable (fun x=>labelValue (X x) (S x) q) μ)(hY:∀q,Integrable (fun y=>labelValue (Y y) (T y) q) ν)
    {G:Params p→ℝ}(sf:ContDiff ℝ 6 G)(z:Params p):
    (∫w:Ω×Ξ,cubicOp (rowU (X w.1)) (rowV (S w.1)) (cubicOp (rowU (Y w.2)) (rowV (T w.2)) G) z ∂μ.prod ν)=
    ∑a:CubicLabel p,∑b:CubicLabel p,(∫x,labelValue (X x) (S x) a ∂μ)*(∫y,labelValue (Y y) (T y) b ∂ν)*
      wordD (labelDir a++labelDir b) G z:=by
  simp_rw [cubic_square_native G sf]
  let W(a b:CubicLabel p):=wordD (labelDir a++labelDir b) G z
  have int(a b:CubicLabel p):Integrable (fun w:Ω×Ξ=>labelValue (X w.1) (S w.1) a*labelValue (Y w.2) (T w.2) b*W a b) (μ.prod ν):=
    ((hX a).mul_prod (hY b)).mul_const _
  rw [integral_finset_sum _ (fun a _=>integrable_finset_sum _ (fun b _=>int a b))]
  simp_rw [integral_finset_sum _ (fun b _=>int _ b),integral_mul_const]
  apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _
  rw [integral_prod_mul (μ:=μ) (ν:=ν) (f:=fun x=>labelValue (X x) (S x) a) (g:=fun y=>labelValue (Y y) (T y) b)]

theorem observed_label {p}(P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)(a:CubicLabel p):
    Integrable (fun x:Vec p=>labelValue x (fun j=>x j^2) a) (P:Measure _) ∧
    (∫x:Vec p,labelValue x (fun j=>x j^2) a ∂(P:Measure _))=labelThird P a:=by
  have iq(i j k:Fin p):Integrable (fun x:Vec p=>x i*(x j*x k)) (P:Measure _):=by
    convert (MomentJets.self_agreement P (D:=6) (by decide) mom [i,j,k] (by simp)).1 using 1
    funext x;simp [MomentJets.raw]
  cases a with
  | inl a=>rcases a with ⟨i,j,k⟩;exact ⟨(iq i j k).div_const _,by simp [labelValue,labelThird,third,integral_div,mul_assoc]⟩
  | inr a=>cases a with
    | inl a=>rcases a with ⟨i,j⟩
             exact ⟨by simpa [labelValue,pow_two] using (iq i j j).div_const (2:ℝ),
               by simp [labelValue,labelThird,third,integral_div,pow_two,mul_assoc,mul_left_comm,mul_comm]⟩
    | inr a=>rcases a with ⟨i,j⟩
             exact ⟨by simpa [labelValue,pow_two] using (iq i j j).div_const (2:ℝ),
               by simp [labelValue,labelThird,third,integral_div,pow_two,mul_assoc,mul_left_comm,mul_comm]⟩

theorem reference_label {p}(A:Matrix (Fin p) (Fin p) ℝ)(a:CubicLabel p):
    Integrable (fun g:Vec p=>labelValue (A.mulVec g) 1 a) (Occupancy.gaussianColumn p) ∧
    (∫g:Vec p,labelValue (A.mulVec g) 1 a ∂Occupancy.gaussianColumn p)=0:=by
  let μ:=Occupancy.gaussianColumn p
  have od(g:Vec p):labelValue (A.mulVec (-g)) 1 a= -labelValue (A.mulVec g) 1 a:=by
    rw [Matrix.mulVec_neg];cases a with | inl a=>simp [labelValue,neg_div] | inr q=>cases q <;> simp [labelValue,neg_div]
  have sym:MeasurePreserving (fun x:Vec p=>-x) μ μ:=measurePreserving_pi (fun _:Fin p=>Occupancy.N01) (fun _:Fin p=>Occupancy.N01) (fun _=>by
    refine ⟨measurable_neg,?_⟩;simpa using (ProbabilityTheory.gaussianReal_map_const_mul (μ:=0) (v:=1) (-1)))
  have zero:=sym.integral_comp measurableEmbedding_neg (fun g=>labelValue (A.mulVec g) 1 a)
  change (∫g:Vec p,labelValue (A.mulVec (-g)) 1 a ∂μ)=_ at zero
  simp_rw [od,integral_neg] at zero
  refine ⟨?_,by linarith only [zero]⟩
  have mg(i:Fin p):Measurable (fun g:Vec p=>A.mulVec g i):=by unfold Matrix.mulVec dotProduct;fun_prop
  have ij(i j:Fin p):MemLp (fun g:Vec p=>A.mulVec g i*A.mulVec g j) 2 μ:=by
    apply (memLp_two_iff_integrable_sq ((mg i).mul (mg j)).aestronglyMeasurable).mpr
    have q:Integrable (fun g:Vec p=>A.mulVec g i*A.mulVec g j*A.mulVec g i*A.mulVec g j) μ:=(wick_four_factors_integrable (A i) (A j) (A i) (A j)).1
    convert q using 1;funext x;ring
  have one(i:Fin p):MemLp (fun g:Vec p=>A.mulVec g i) 2 μ:=by
    apply (memLp_two_iff_integrable_sq (mg i).aestronglyMeasurable).mpr
    have a:= (gaussian_linear_moments (A i) (A i)).2.1
    simpa [μ,pow_two,gaussLin,Occupancy.aff,Matrix.mulVec,dotProduct] using a
  cases a with
  | inl a=>rcases a with ⟨i,j,k⟩;exact ((one i).integrable_mul (ij j k)).div_const _
  | inr a=>cases a <;> simpa [labelValue] using ((one _).integrable (by norm_num)).div_const (2:ℝ)

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.reference_label
#print axioms SelfNormalized.EmpiricalPrepivot.cubic_second_expectation
