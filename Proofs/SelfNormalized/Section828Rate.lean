import SelfNormalized.Section828Transfer

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1800000
variable {n p m : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

/-- The remaining analytic input. The cutoff χ and the central chart are
fixed before choosing any sample size or any frequency kernel. -/
def ProfileEstimates (P:RowLaw p) (κ M η:ℝ):Prop:=
  ∀(D H T:ℝ)(χ:ScatterSpace p→ℝ),
    0<D → 0≤H → 0<T → 4*D≤1/2 → 36*(p:ℝ)*(4*D)≤κ/2 →
    ChartReady (η/2) D H (correl P) χ →
    ∃b C N:ℝ, 0≤b ∧ 0<C ∧ 0<N ∧
    ∀n:ℕ,∀[NeZero n],N<(n:ℝ)^2 →
    ∀(w:NumSpace p→ℂ)(K:NumSpace p→ℝ)(d₀:Rows n p),
    KernelLaw n T w K → (∀s,w (-s)=w s) → d₀∉badScatter P n D →
    (∀v,2*D<‖v‖→χ v=0) →
    ∀a∈Icc η (1-η),∃f,MovingProfiles P w χ d₀ η T M a b (C*(1+log (n:ℝ))^2) f

omit [NeZero n] in
theorem rate_of_profiles (P:RowLaw p) (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η<1/2)
    (est:ProfileEstimates P κ M η):
    ∃C:ℝ, 0<C ∧ ∀n:ℕ,∀[NeZero n],
      uniformError P (twoRun (n:=n) runOneLaw runTwoLaw) η ≤
        C*(1+log (n:ℝ))^3/(n:ℝ)^2:=by
  obtain ⟨N,D,H,T,B,A,F,L,R,χ,np,dp,hn,tp,_,_,fp,ln,rp,ds,sm,ready,model⟩:=
    pointwise_difference P std hm sp kp up gap bp ru ep eu
  obtain ⟨b₀,C,Y,bn,cp,yp,pr⟩:=est D H T χ dp hn tp ds sm ready
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  let X:=N+Y+32*p/η+(2/η)^2
  let Z:=R+3*L+T+C+8*(1+(F+b₀))*C
  have xp:0<X:=by unfold X;positivity
  have zp:0<Z:=by unfold Z;positivity
  refine ⟨X+Z,by positivity,?_⟩
  intro n inst
  have nn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let l:=1+log (n:ℝ)
  have lo:1≤l:=le_add_of_nonneg_right (log_natCast_nonneg n)
  have l3:1≤l^3:=one_le_pow₀ lo
  have l2:l^2≤l^3:=pow_le_pow_right₀ lo (by decide)
  have non:(Icc η (1-η)).Nonempty:=⟨η,le_rfl,by linarith⟩
  apply csSup_le (non.image _)
  rintro _ ⟨a,ha,rfl⟩
  rcases le_or_gt ((n:ℝ)^2) X with small|large
  · have t:coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a ∈ Icc (0:ℝ) 1:=
      ⟨measureReal_nonneg,measureReal_le_one⟩
    have v:1≤(X+Z)*l^3/(n:ℝ)^2:=(one_le_div (by positivity)).mpr
      (small.trans ((le_add_of_nonneg_right zp.le).trans
        (le_mul_of_one_le_right (by positivity) l3)))
    refine le_trans ?_ v
    rw [abs_le];constructor <;>linarith only [t.1,t.2,ha.1,ha.2,ep]
  have g:0<32*(p:ℝ)/η:=by positivity
  have e:0≤(2/η)^2:=sq_nonneg _
  unfold X at large
  have sh:1/(n:ℝ)≤η/2:=by
    have u:2/η≤(n:ℝ):=le_of_sq_le_sq (by linarith only [np,yp,g,large]) nn.le
    rw [div_le_iff₀ nn]
    linarith only [(div_le_iff₀ ep).mp u]
  have le:1/(n:ℝ)^2≤(η/2)/(16*(p:ℝ)):=by
    have u:32*(p:ℝ)/η≤(n:ℝ)^2:=by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [(div_le_iff₀ ep).mp u]
  have rs:1/(n:ℝ)^2≤η/8:=by
    have z:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
    refine le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [ep,z]
  obtain ⟨w,K,d₀,S,q,sym,hd,cut,bad,m,f⟩:=model n (by linarith) sh
  obtain ⟨_,ci,re⟩:=f a ha
  obtain ⟨v,prof⟩:=pr n (by linarith) w K d₀ q sym hd cut a ha
  have h:=profile_transfer hm (pop_correlation P std hm sp) kp up dp ds sm ep ready q
    tp.le le cut hd bn fp.le rs ha bad m ci re prof
  refine h.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  have p₀:0≤R+3*L+T:=by positivity
  have s:=le_mul_of_one_le_right p₀ l3
  have u:=mul_le_mul_of_nonneg_left l2 cp.le
  have v₀:=mul_nonneg xp.le (zero_le_one.trans l3)
  unfold Z
  unfold l at s u v₀
  linarith only [s,u,v₀]

#print axioms rate_of_profiles

end SelfNormalized.TwoRunBounds.Pop
end
