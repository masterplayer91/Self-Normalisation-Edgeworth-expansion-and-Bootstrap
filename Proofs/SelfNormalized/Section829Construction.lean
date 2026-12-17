import SelfNormalized.Section829Activate
import SelfNormalized.Section829Unified

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

omit [NeZero n] in
/-- The Fourier and moment bounds for the charts used by the actual
decision. All regularity inputs on χ and the profiles are produced in
pointwise_plus, and every sample-dependent constant is uniform in a. -/
theorem proved_profiles (P:RowLaw p) (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η<1/2)
    (dp:0<D) (hn:0≤H) (tp:0<T) (ds:4*D≤1/2) (sm:36*(p:ℝ)*(4*D)≤κ/2)
    (ready:ChartReady (η/2) D H (correl P) χ) (lip:CutLip χ):
    ∃b C N:ℝ, 0≤b ∧ 0<C ∧ 0<N ∧
    ∀n:ℕ,∀[NeZero n],N<(n:ℝ)^2 →
    1/(n:ℝ)≤η/2 → 1/(n:ℝ)^2≤(η/2)/(16*p) → 1/(n:ℝ)^2≤η/8 →
    ∀(w:NumSpace p→ℂ)(K:NumSpace p→ℝ)(d₀:Rows n p),
    KernelLaw n T w K → d₀∉badScatter P n D →
    (∀v,2*D<‖v‖→χ v=0) →
    (∀t∈Icc (η/2) (1-η/2),SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ t))) →
    ∀a∈Icc η (1-η),∃f,MovingProfiles P w χ d₀ η T M a b (C*(1+log (n:ℝ))^2) f:=by
  have cor:=pop_correlation P std hm sp
  obtain ⟨A,an,cl⟩:=lip
  obtain ⟨L,chart⟩:=box_chart cor kp up (show 0≤4*D by positivity) ds sm (half_pos ep)
  obtain ⟨F,fp,mark⟩:=moment_profile cor kp dp ds sm hn ep
  obtain ⟨C,N,cp,np,ok⟩:=mode_analysis P hm gap bp ru 22
  have lp:=zero_lt_one.trans_le chart.pos
  let J:=boxPrice p (L+1)*(1+A+F)
  have jp:0<J:=by
    have:=boxPrice_pos p (show 0≤L+1 by positivity)
    unfold J;positivity
  let X:=2+(1+(p:ℝ)*8)+F+J
  refine ⟨F,totalFactor p L C F T M η,N+X^2,fp.le,
    zero_lt_one.trans_le (total_one ..),by positivity,?_⟩
  intro n inst large sh le rs w K d₀ q hd cut smooth a ha
  have np':0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have nn:X≤(n:ℝ):=le_of_sq_le_sq (by linarith only [large,np]) np'.le
  have an':=ok n (by linarith only [large,sq_nonneg X])
  unfold X at nn
  have pp:0≤(p:ℝ):=Nat.cast_nonneg p
  have n2:2≤(n:ℝ):=by linarith only [nn,fp,jp,pp]
  have n8:1+(p:ℝ)*8≤(n:ℝ):=by linarith only [nn,fp,jp]
  have fn:F≤(n:ℝ):=by linarith only [nn,jp,pp]
  have js:J≤(n:ℝ)^16:=(show J≤(n:ℝ) by linarith only [nn,fp,pp]).trans
    (le_self_pow₀ (by linarith only [n2]) (by decide))
  have ca:a∈Icc (η/2) (1-η/2):=by constructor <;> linarith only [ep,ha.1,ha.2]
  have near:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  have cb:=(ready le d₀ near a ca w q.wc q.bd).1
  have field:=make_field cor kp dp ds sm ep chart hd cut cb cl an fp.le q n2 n8 js le
  obtain ⟨h,clip,size,approx,hlip⟩:=mark n w χ d₀ a hd cut (smooth _ ca)
  have l:AtLevel w χ d₀ η L F a H h:=
    ⟨field,fn,eu,ha,sh,clip,size,approx,hlip,smooth⟩
  have dn:=trialDerivative_nonneg cor kp up dp ds sm (half_pos ep) hd cut q cb hn
    l.current l.next (smooth _ l.current) (smooth _ l.next)
  exact ⟨moved a h,l.profiles hm cp an' q tp hn rs dn⟩

#print axioms proved_profiles

end SelfNormalized.TwoRunBounds.Pop
end
