import OrdinaryStandardFitted
import OrdinaryGoodEvent
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalMoments

def rawSecond {n p:ℕ}(h:ℝ)(x:Rows n p)(i j:Fin p):ℝ:=h^2*∑r,x r i*x r j
def rawMean {n p:ℕ}(h:ℝ)(x:Rows n p)(i:Fin p):ℝ:=h^2*∑r,x r i

/-- The actual centered empirical cross-scatter is the raw second moment
minus the product of the two raw means, in the exact finite-sample conventions. -/
theorem inSample_raw {n p:ℕ}(h:ℝ)(hs:(n:ℝ)*h^2=1)(x:Rows n p)(i j:Fin p):
    inSample x i j=rawSecond h x i j-rawMean h x i*rawMean h x j:=by
  have n0:(n:ℝ)≠0:=by intro hn;rw [hn,zero_mul] at hs;norm_num at hs
  have inv:(n:ℝ)⁻¹=h^2:=by field_simp;linarith
  let a:=rawMean h x i;let b:=rawMean h x j
  have ce(u:Fin p)(r:Fin n):centered x r u=x r u-rawMean h x u:=by dsimp [centered,rawMean];rw [div_eq_mul_inv,inv,mul_comm (∑ _,_)]
  dsimp only [inSample];rw [inv];simp_rw [ce]
  have pp(r:Fin n):(x r i-a)*(x r j-b)=x r i*x r j-b*x r i-a*x r j+a*b:=by ring
  change h^2*(∑r,(x r i-a)*(x r j-b))=_
  simp_rw [pp];rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp [a,b,rawMean,rawSecond]
  linear_combination (h^2*(∑ r,x r i))*(h^2*(∑r,x r j))*hs

theorem rawSecond_norm {n p:ℕ}(x:Rows n p){h:ℝ}(hp:0<h)(j:Fin p):
    h*columnNorm x j=sqrt (rawSecond h x j j):=by
  dsimp only [rawSecond,columnNorm];simp_rw [←sq];rw [sqrt_mul (sq_nonneg h),sqrt_sq hp.le]

theorem sample_mark_id {m k p:ℕ}(P:RowLaw p){h:ℝ}(hs:((m+k:ℕ):ℝ)*h^2=1)(z:Rows m p×Rows k p)
    (u:∀i,mask h (glue m k z i)=glue m k z i)(i j:Fin p):
    rawSecond h (glue m k z) i j=correl P i j+scatterMark P h i j z.1+scatterMark P h i j z.2 ∧
    rawMean h (glue m k z) i=meanMark h i z.1+meanMark h i z.2 ∧
    h^2*(∑r,‖glue m k z r‖^3)=foldThird h z.1+foldThird h z.2:=by
  let δ:=fun y:Vec p=>mask h y i*mask h y j-correl P i j
  have e:=sum_glue z δ
  dsimp only [δ] at e
  simp_rw [u] at e
  rw [Finset.sum_sub_distrib] at e;simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  constructor
  · dsimp only [rawSecond,scatterMark]
    linear_combination h^2*e+(correl P i j)*hs
  constructor
  · dsimp only [rawMean,meanMark];rw [←mul_add,←sum_glue z (fun y=>mask h y i)];simp_rw [u]
  · dsimp only [foldThird];rw [←mul_add,←sum_glue z (fun y=>‖mask h y‖^3)];simp_rw [u]

/-- Individual square-deviation budgets needed for both the sample spectral
neighborhood and the Taylor argument. Constants are independent of n. -/
theorem fold_mark_dominates {m p:ℕ}(P:RowLaw p){h:ℝ}(hp:0<h)(x:Rows m p)(i j:Fin p):
    scatterMark P h i j x^2≤foldWidth P h x ∧ meanMark h i x^2≤foldWidth P h x ∧
    h*(1+foldThird h x)≤foldWidth P h x:=by
  let S(a b:Fin p):=scatterMark P h a b x^2
  let V(a:Fin p):=meanMark h a x^2
  have sp(a b):0≤S a b:=sq_nonneg _
  have vp(a):0≤V a:=sq_nonneg _
  have lp:0≤h*(1+foldThird h x):=by dsimp [foldThird];positivity
  have cs:S i j≤∑a,∑b,S a b:=(Finset.single_le_sum (f:=fun b=>S i b) (fun b _=>sp i b) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun a=>∑b,S a b) (fun a _=>Finset.sum_nonneg fun b _=>sp a b) (Finset.mem_univ i))
  have cv:V i≤∑a,V a:=Finset.single_le_sum (fun a _=>vp a) (Finset.mem_univ i)
  have sd:0≤∑a,∑b,S a b:=Finset.sum_nonneg fun a _=>Finset.sum_nonneg fun b _=>sp a b
  have vd:0≤∑a,V a:=Finset.sum_nonneg fun a _=>vp a
  dsimp only [foldWidth];change S i j≤_ ∧ V i≤_ ∧ _
  change S i j≤(∑a,∑b,S a b)+(∑a,V a)+_ ∧ V i≤(∑a,∑b,S a b)+(∑a,V a)+_ ∧ _≤(∑a,∑b,S a b)+(∑a,V a)+_
  exact ⟨by linarith,by linarith,by linarith⟩
end SelfNormalized.OrdinaryCLT
