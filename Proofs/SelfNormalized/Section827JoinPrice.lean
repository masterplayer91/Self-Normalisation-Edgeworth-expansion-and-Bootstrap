import SelfNormalized.Section827JoinVariation
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable [NeZero p] {M κ U b ρ η D B C c K T:ℝ}
variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

variable {x:Rows n p} {V L:ℝ}

namespace Pop

theorem rank_variation (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η≤1/2):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,∀[NeZero n],∀s∈Icc η (1-η),∀t∈Icc η (1-η),
      |(cdf P n s-s)-(cdf P n t-t)|≤C/(n:ℝ)^2+(s-t)^2:=by
  obtain ⟨L,N,c,K,H,B,U',C,T,V,J,χ,lp,np,cp,k,h,b',up',cc,tp,vp,jp,zero,good⟩:=
    coupled_design P std hm sp kp up gap bp ru ep eu
  let F:=2*(T+16*p)+jetSlope p K c V^2
  have fp:0<F:=by unfold F;positivity
  refine ⟨2*N+F*|1+p*M|+2*J*L,by positivity,?_⟩
  intro n inst s hs t ht
  rcases lt_or_ge N ((n:ℝ)^2) with large|small
  · obtain ⟨w,Mol,d₀,q,sym,le,pop,env,bd⟩:=good n large
    refine variation_price (h:=commonBias w χ d₀) hm jp fp
      (pop s hs).1 (pop t ht).1 (env s hs) (env t ht) (pop s hs).2 (pop t ht).2 bd ?_
    intro x hx
    have g:CoupledDesign w χ η c K H B U' C V T d₀ x:=not_not.mp hx
    exact g.variation ep k.le cp vp.le tp.le hs ht
  have v (s:ℝ) (hs:s∈Icc η (1-η)):|cdf P n s-s|≤1:=by
    have l:0≤cdf P n s:=measureReal_nonneg
    have u:cdf P n s≤1:=measureReal_le_one
    rw [abs_le];constructor <;> linarith [hs.1,hs.2]
  refine (abs_sub ..).trans ((add_le_add (v s hs) (v t ht)).trans ?_)
  have nn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  apply le_add_of_le_of_nonneg _ (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  linarith only [small,show 0≤F*|1+p*M| by positivity,show 0≤2*J*L by positivity]

def outerPrice (η:ℝ):ℝ:=1+32/η^2

theorem outside_price {s t:ℝ} (ep:0<η) (ht:t∈Icc η (1-η))
    (o:s∉Icc (η/2) (1-η/2)) (h:|t-s|≤4)
    (P:RowLaw p) (n:ℕ):
    |(cdf P n s-s)-(cdf P n t-t)|≤outerPrice η*(s-t)^2:=by
  have e:η^2/4≤(s-t)^2:=by
    by_cases l:s<η/2
    · nlinarith [sq_nonneg (t-s-η/2),mul_nonneg ep.le
        (show 0≤t-s-η/2 by linarith [ht.1])]
    have u:1-η/2<s:=lt_of_not_ge (fun y=>o ⟨le_of_not_gt l,y⟩)
    nlinarith [sq_nonneg (s-t-η/2),mul_nonneg ep.le
      (show 0≤s-t-η/2 by linarith [ht.2])]
  have l:8≤outerPrice η*(s-t)^2:=by
    unfold outerPrice
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    linarith only [e]
  have v (a:ℝ):0≤cdf P n a ∧ cdf P n a≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
  rw [abs_le] at h ⊢
  constructor <;> linarith only [v s,v t,l,h]
#print axioms rank_variation
end Pop

end SelfNormalized.TwoRunBounds
end
