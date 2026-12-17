import Theorem43SingleEven
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip EvenFit
set_option maxHeartbeats 1800000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U:ℝ}

def pairRows (x:Rows n p) (w:Vec n):Rows n p:=fun i j=> w i*x i j
def oneProduct (z:Vec p × ℝ):Vec p:=fun j=>z.2*z.1 j

theorem oneProduct_meas:Measurable (oneProduct (p:=p)):=by unfold oneProduct;fun_prop

def jointRaw (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ):ProbabilityMeasure (Vec p):=
  ⟨((P:Measure (Vec p)).prod (ν:Measure ℝ)).map oneProduct,
    isProbabilityMeasure_map oneProduct_meas.aemeasurable⟩

theorem jointRaw_mp (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (n:ℕ):
    MeasurePreserving (fun z=>pairRows z.1 z.2) ((sample P n).prod (sample ν n))
      (sample (jointRaw P ν) n):=by
  have b:=measurePreserving_arrowProdEquivProdArrow (Vec p) ℝ (Fin n)
    (fun _=>(P:Measure (Vec p))) (fun _=>(ν:Measure ℝ))
  have two:=b.symm (MeasurableEquiv.arrowProdEquivProdArrow (Vec p) ℝ (Fin n))
  have three:MeasurePreserving (fun z:Fin n→Vec p × ℝ=>fun i=>oneProduct (z i))
      (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)).prod (ν:Measure ℝ))) (sample (jointRaw P ν) n):=by
    apply measurePreserving_pi
    intro i
    exact ⟨oneProduct_meas,rfl⟩
  exact three.comp two

theorem jointRaw_pow (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (f:Vec p→ℝ)
    (fm:Measurable f) (hom:∀x:Vec p,∀r:ℝ,f (fun i=>r*x i)=r*f x) (m:ℕ):
    (∫y,f y^m ∂(jointRaw P ν:Measure (Vec p)))=
      (∫x,f x^m ∂(P:Measure (Vec p)))*(∫w,w^m ∂(ν:Measure ℝ)):=by
  change (∫y,f y^m ∂((P:Measure (Vec p)).prod (ν:Measure ℝ)).map oneProduct)=_
  rw [integral_map oneProduct_meas.aemeasurable (fm.pow_const m).aestronglyMeasurable]
  have e(z:Vec p × ℝ): f (oneProduct z)^m=f z.1^m*z.2^m:=by unfold oneProduct;rw [hom,mul_pow,mul_comm]
  simp_rw [e]
  exact integral_prod_mul (μ:=(P:Measure (Vec p))) (ν:=(ν:Measure ℝ))
    (fun x=>f x^m) (fun w=>w^m)

theorem jointRaw_data (wt:weightClass ν B) {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U):dataClass (jointRaw P ν) (B^4*M) κ U:=by
  constructor
  · intro j
    have e:=jointRaw_pow P ν (fun y=>y j) (measurable_pi_apply j) (fun _ _=>rfl)
    have e1:=e 1
    simp only [pow_one,wt.1,mul_zero] at e1
    have e2:=e 2
    rw [wt.2.1,mul_one,(data.1 j).2.1] at e2
    refine ⟨e1,e2,?_,?_⟩
    · have w4:Integrable (fun w:ℝ=>w^4) (ν:Measure ℝ):=by
        refine (integrable_const (B^4)).mono' (by fun_prop) (wt.2.2.mono fun w hw=>?_ )
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hw 4
      have mp:MeasurePreserving oneProduct ((P:Measure (Vec p)).prod (ν:Measure ℝ))
          (jointRaw P ν:Measure (Vec p)):=⟨oneProduct_meas,rfl⟩
      refine (mp.integrable_comp ((measurable_pi_apply j).pow_const 4).aestronglyMeasurable).mp ?_
      have a:= (data.1 j).2.2.1.mul_prod w4
      simpa only [Function.comp_def,oneProduct,mul_pow,mul_comm] using a
    · have e4:=e 4
      rw [e4,mul_comm]
      have b:(∫w,w^4 ∂(ν:Measure ℝ))≤B^4:=by
        apply le_trans (abs_le.mp (show |∫w,w^4 ∂(ν:Measure ℝ)|≤B^4 from ?_)).2 le_rfl
        rw [←Real.norm_eq_abs]
        have a:=norm_integral_le_of_norm_le (μ:=(ν:Measure ℝ)) (f:=fun w=>w^4)
          (integrable_const (B^4)) (wt.2.2.mono fun w hw=>by rw [Real.norm_eq_abs,abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hw 4)
        simpa using a
      exact mul_le_mul b (data.1 j).2.2.2 (integral_nonneg fun _=>by positivity) (by positivity)
  · intro z
    let f:=fun y:Vec p=>∑j,z j*y j
    have e:=jointRaw_pow P ν f (by unfold f;fun_prop)
      (fun x r=>by unfold f;rw [mul_sum];exact sum_congr rfl fun j _=>by ring) 2
    rw [wt.2.1,mul_one] at e
    dsimp only
    unfold f at e
    rw [e]
    exact data.2 z

theorem jointRaw_cov (wt : weightClass ν B) {P:ProbabilityMeasure (Vec p)}
    (_data : dataClass P M κ U) (j l : Fin p) :
    (∫ y, y j*y l ∂(jointRaw P ν:Measure (Vec p))) = ∫ y, y j*y l ∂(P:Measure (Vec p)):=by
  change (∫y,y j*y l ∂((P:Measure (Vec p)).prod (ν:Measure ℝ)).map oneProduct)=_
  rw [integral_map oneProduct_meas.aemeasurable
    ((measurable_pi_apply j).mul (measurable_pi_apply l)).aestronglyMeasurable]
  have e(z:Vec p × ℝ):oneProduct z j*oneProduct z l=(z.1 j*z.1 l)*z.2^2:=by unfold oneProduct;ring
  simp_rw [e]
  rw [integral_prod_mul (μ:=(P:Measure (Vec p))) (ν:=(ν:Measure ℝ))
    (fun x=>x j*x l) (fun w=>w^2),wt.2.1,mul_one]

end OrdinaryWildThreeHalves.EvenFit.One
