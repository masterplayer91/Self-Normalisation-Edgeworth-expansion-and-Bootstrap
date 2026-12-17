import EmpiricalLinearizedMoments
import OrdinaryIidCoverage
open MeasureTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary

/-- Every measurable scalar functional growing at most quadratically in a vector
of integrable cubed norm is integrable. -/
theorem quadratic_integrable {X E:Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ:Measure X)[IsProbabilityMeasure μ] (z:X→E)(mz:Measurable z)
    (im:Integrable (fun x=>‖z x‖^3) μ)(g:X→ℝ)(mg:Measurable g){A:ℝ}(A0:0≤A)
    (b:∀x,|g x|≤A*(1+‖z x‖^2)):Integrable g μ:=by
  have major(x):1+‖z x‖^2≤2*(1+‖z x‖^3):=by
    rcases le_total 1 ‖z x‖ with hi|lo
    · nlinarith only [mul_nonneg (sq_nonneg ‖z x‖) (sub_nonneg.mpr hi),pow_nonneg (norm_nonneg (z x)) 3]
    · have v:=pow_le_pow_left₀ (norm_nonneg _) lo 2
      norm_num at v;nlinarith only [v,pow_nonneg (norm_nonneg (z x)) 3]
  apply (((integrable_const (μ:=μ) 1).add im).const_mul (2*A)).mono' mg.aestronglyMeasurable
  filter_upwards with x;rw [Real.norm_eq_abs];apply (b x).trans
  change A*(1+‖z x‖^2)≤(2*A)*(1+‖z x‖^3)
  nlinarith only [mul_le_mul_of_nonneg_left (major x) A0]

theorem abs_coord {p:ℕ}(x:Vec p)(j:Fin p):|x j|≤‖x‖:=by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j

theorem masked_inputs {p:ℕ}[NeZero p](P:RowLaw p){h M:ℝ}
    (mom:momentBound P 3 M)(hp:0<h):
    let μ:=(P:Measure (Vec p));let W:=mask (p:=p) h
    (∀j,Integrable (fun x:Vec p=>x j) μ ∧ Integrable (fun x=>(W x) j) μ) ∧
    (∀i j,Integrable (fun x:Vec p=>x i*x j) μ ∧ Integrable (fun x=>(W x) i*(W x) j) μ):=by
  intro μ W
  letI:IsProbabilityMeasure μ:=P.2
  obtain ⟨im,_⟩:=sup_third P mom
  have mW:Measurable W:=mask_meas h
  have ab(x)(j):|(W x) j|≤‖x‖:=(abs_coord (W x) j).trans (mask_small hp x).1
  have low(x:Vec p):‖x‖≤1+‖x‖^2:=by nlinarith only [sq_nonneg (‖x‖-1)]
  have fn(g:Vec p→ℝ)(mg:Measurable g)(b:∀x,|g x|≤1+‖x‖^2):Integrable g μ:=
    quadratic_integrable μ id measurable_id im g mg zero_le_one (by simpa using b)
  constructor
  · intro j;exact ⟨fn _ (measurable_pi_apply _) (fun x=>(abs_coord x _).trans (low x)),
      fn _ ((measurable_pi_apply _).comp mW) (fun x=>(ab x _).trans (low x))⟩
  · have prod {x:Vec p}{a b:ℝ}(aa:|a|≤‖x‖)(bb:|b|≤‖x‖):|a*b|≤1+‖x‖^2:=by
      rw [abs_mul];nlinarith only [mul_le_mul aa bb (abs_nonneg b) (norm_nonneg x)]
    intro i j;exact ⟨fn _ (by fun_prop) (fun x=>prod (abs_coord x _) (abs_coord x _)),
      fn _ (by fun_prop) (fun x=>prod (ab x _) (ab x _))⟩

/-- The concrete linearized score uses all cross-scatter entries and arbitrary
joint skewness. Its nonzero mean after masking costs O(h² M3), hence O(h M3)
after scaling a full n-row sum by h. -/
def faceCorrection {p:ℕ}(P:RowLaw p)(L:Fin p→Fin p→Fin p→ℝ)(w:Vec p):Vec p:=
  fun j=>∑i,∑k,L j i k*(w i*w k-correl P i k)

def faceRow {p:ℕ}(P:RowLaw p)(L:Fin p→Fin p→Fin p→ℝ)(h:ℝ)(x:Vec p):Vec p:=
  mask h x-h • faceCorrection P L (mask h x)

theorem faceRow_meas {p:ℕ}(P:RowLaw p)(L:Fin p→Fin p→Fin p→ℝ)(h:ℝ):Measurable (faceRow P L h):=by
  unfold faceRow faceCorrection;apply (mask_meas h).sub
  apply measurable_const.smul
  have mm(i:Fin p):Measurable (fun x:Vec p=>mask h x i):=(measurable_pi_apply i).comp (mask_meas h)
  apply measurable_pi_lambda;intro j;fun_prop

theorem faceRow_drift {p:ℕ}[NeZero p](P:RowLaw p){h M K:ℝ}
    (std:standardRows P)(mom:momentBound P 3 M)(hp:0<h)
    (L:Fin p→Fin p→Fin p→ℝ)(bound:∀j i k,|L j i k|≤K)(j:Fin p):
    |∫x,faceRow P L h x j ∂(P:Measure _)|≤
      h^2*((p:ℝ)*M)*(1+(p:ℝ)^2*K):=by
  let μ:=(P:Measure (Vec p))
  letI:IsProbabilityMeasure μ:=P.2
  let W:=mask (p:=p) h
  let J:=(p:ℝ)*M
  obtain ⟨ci,si⟩:=masked_inputs P mom hp
  obtain ⟨first,second,_,_⟩:=mask_budget P mom hp
  have mean:|∫x,(W x) j ∂μ|≤h^2*J:=by
    have b:=first j;rw [integral_sub (ci j).2 (ci j).1,(std j).1,sub_zero] at b;exact b
  let F(i k:Fin p)(x:Vec p):=(W x) i*(W x) k-correl P i k
  have fi(i k):Integrable (F i k) μ:=(si i k).2.sub (integrable_const _)
  have bias(i k):|∫x,F i k x ∂μ|≤h*J:=by
    have b:=second i k
    rw [integral_sub (si i k).2 (si i k).1] at b
    dsimp only [F];rw [integral_sub (si i k).2 (integrable_const _),integral_const];simpa [correl,μ] using b
  let A(i k:Fin p):=L j i k
  let coeff (i k:Fin p)(x:Vec p):=A i k*F i k x
  have cI(i k):Integrable (coeff i k) μ:=(fi i k).const_mul _
  have bC(i k):|∫x,coeff i k x ∂μ|≤K*(h*J):=by
    dsimp only [coeff];rw [integral_const_mul,abs_mul]
    exact mul_le_mul (bound j i k) (bias i k) (abs_nonneg _) ((abs_nonneg _).trans (bound j i k))
  have allI(i):Integrable (fun x=>∑k,coeff i k x) μ:=integrable_finset_sum _ (fun k _=>cI i k)
  have sumI:Integrable (fun x=>∑i,∑k,coeff i k x) μ:=integrable_finset_sum _ (fun i _=>allI i)
  have sumBound:|∫x,∑i,∑k,coeff i k x ∂μ|≤(p:ℝ)^2*K*(h*J):=by
    rw [integral_finset_sum _ (fun i _=>allI i)];simp_rw [integral_finset_sum _ (fun k _=>cI _ k)]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s:=Finset.univ) (fun k _=>bC i k)))).trans_eq
    simp;ring
  change |∫x,(W x) j-h*(∑i,∑k,coeff i k x) ∂μ|≤_
  rw [integral_sub (ci j).2 (sumI.const_mul _),integral_const_mul]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos hp]
  apply (add_le_add mean (mul_le_mul_of_nonneg_left sumBound hp.le)).trans_eq
  dsimp [J];ring
end SelfNormalized.OrdinaryCLT
