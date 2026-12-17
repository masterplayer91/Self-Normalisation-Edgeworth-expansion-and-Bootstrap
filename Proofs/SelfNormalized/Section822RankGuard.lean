import SelfNormalized.Section822RankFreeze

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



variable {M₆ K δ:ℝ}

theorem center_estimates {x y p q u v a h b:ℝ}
    (xy:x^2+y^2≤h) (pu:|p-u|≤a) (qv:|q-v|≤a)
    (u0:0≤u) (u1:u≤1) (v0:0≤v) (v1:v≤1) (bn:0≤b):
    (p+x-u)^2≤2*(a^2+h+b) ∧ |q-p+(y-x)|≤2+8*(a^2+h+b):=by
  have A:=pow_le_pow_left₀ (abs_nonneg _) pu 2
  have B:=pow_le_pow_left₀ (abs_nonneg _) qv 2
  rw [sq_abs] at A B
  have hn:0≤h:=by linarith only [xy,sq_nonneg x,sq_nonneg y]
  have eq: (q-p+(y-x)-(v-u))^2≤8*(a^2+h+b):=by
    linarith only [sq_nonneg ((q-v)+(p-u)),sq_nonneg (y+x),
      sq_nonneg ((q-v)-(p-u)-(y-x)),A,B,xy,hn,bn]
  constructor
  · linarith only [A,xy,sq_nonneg ((p-u)-x),sq_nonneg y,bn]
  · rw [abs_le]
    constructor
    · linarith only [eq,u1,v0,sq_nonneg (q-p+(y-x)-(v-u)+1/2)]
    · linarith only [eq,v1,u0,sq_nonneg (q-p+(y-x)-(v-u)-1/2)]

theorem frozen_estimates [NeZero n] [NeZero p]
    (data:dataClass6 P M κ U M₆) (kp:0<κ) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (rp:0<r) (rb:r≤topRadius n p L)
    (ru:rate n p≤1) (x:Rows n p) (w:Vec n):
    (baseOuter P A r L x-rankCenter A r L x)^2≤2*rankEnergy P A r κ U L η M₆ x w ∧
    |frozenGap P A r L x w|≤2+8*rankEnergy P A r κ U L η M₆ x w:=by
  letI:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
  let t:=cappedPoint r (topRadius n p L) (OrdinaryWildThreeHalves.score x)
  have a:=capped_bounds (t:=OrdinaryWildThreeHalves.score x) rp rb
  have b:=capped_bounds (t:=OrdinaryWildThreeHalves.score (resample x w)) rp rb
  have f:=center_estimates (pair_energy data.1 kp up ep A fac cent a.2.2 a.2.1 a.2.2 a.2.1 x w)
    (population_distance data kp up ep A fac cent a.2.2 a.2.1 ru)
    (population_distance data kp up ep A fac cent b.2.2 b.2.1 ru)
    measureReal_nonneg measureReal_le_one measureReal_nonneg measureReal_le_one
    (sq_nonneg (rankWidth n A r κ U L (gramDiff P x+gramNoise id x w)))
  rw [map_add (gramResponse n P A t),add_sub_cancel_left] at f
  exact f

def guardPrice (K δ:ℝ):=2*(1+signCost K δ)+8+16/δ^2
theorem guard_pos (K:ℝ) (dp:0<δ):0<guardPrice K δ:=by
  have:=sign_cost_nonneg K dp;unfold guardPrice;positivity

theorem signed_guard {W E X Y Z F:ℝ} (dp:0<δ) (du:δ<1/2)
    (en:0≤E) (wn:0≤W) (mid:F∈Icc δ (1-δ))
    (x:(X-F)^2≤2*E) (z:|Z|≤2+8*E)
    (g:|Y-X-Z|≤|Z|/2+signCost K δ*E)
    (h:guardPrice K δ*(W+E)< |Z|):
    W<X ∧ X+W<1 ∧ W<1 ∧ (Z<0 → Y+W<X) ∧ (0<Z → X+W<Y):=by
  have cn:=sign_cost_nonneg K dp
  have ce:=mul_nonneg cn en
  have cw:=mul_nonneg cn wn
  have d:=mul_nonneg (show 0≤16/δ^2 by positivity) (add_nonneg wn en)
  unfold guardPrice at h
  have a:16/δ^2*(W+E)<2:=by linarith only [h,z,ce,cw,en,wn]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity:0<δ^2)] at a
  have b:W<δ/2:=by nlinarith only [a,du,dp,en]
  have l:δ/2<X:=by
    by_contra! hx
    have h':δ/2≤F-X:=by linarith only [hx,mid.1]
    linarith only [pow_le_pow_left₀ (half_pos dp).le h' 2,a,wn,x]
  have u:X<1-δ/2:=by
    by_contra! hx
    have h':δ/2≤X-F:=by linarith only [hx,mid.2]
    linarith only [pow_le_pow_left₀ (half_pos dp).le h' 2,a,wn,x]
  have e:2*(W+signCost K δ*E)< |Z|:=by linarith only [h,d,cw,en,wn]
  refine ⟨b.trans l,by linarith only [b,u],by linarith only [b,du],?_,?_⟩
  · intro zn;rw [abs_of_neg zn] at g e;linarith only [e,(abs_le.mp g).2]
  · intro zp;rw [abs_of_pos zp] at g e;linarith only [e,(abs_le.mp g).1]

end OrdinaryWildThreeHalves.EvenFit.One
