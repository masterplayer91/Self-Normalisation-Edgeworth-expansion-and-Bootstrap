import SelfNormalized.Section829Construction
import SelfNormalized.Section823TwoRun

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

open OrdinaryWildThreeHalves (logSize logSize_ge_one)
omit [NeZero n] in
/-- Fixed-dimensional same-sample accuracy, for the exact two conditional rank quantiles. -/
theorem same_sample_pointwise (P:RowLaw p) (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η<1/2):
    ∃C:ℝ, 0<C ∧ ∀n:ℕ,∀[NeZero n],
      uniformError P (twoRun (n:=n) runOneLaw runTwoLaw) η ≤
        C*(1+log (n:ℝ))^3/(n:ℝ)^2:=by
  obtain ⟨N,D,H,T,B,A,F,L,R,χ,np,dp,hn,tp,_,_,fp,ln,rp,ds,sm,ready,lχ,model⟩:=
    pointwise_plus P std hm sp kp up gap bp ru ep eu
  obtain ⟨b₀,C,Y,bn,cp,yp,pr⟩:=proved_profiles P std hm sp kp up gap bp ru ep eu dp hn tp ds sm ready lχ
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
  obtain ⟨w,K,d₀,S,q,sym,hd,cut,bad,smooth,m,f⟩:=model n (by linarith) sh
  obtain ⟨_,ci,re⟩:=f a ha
  obtain ⟨v,prof⟩:=pr n (by linarith) sh le rs w K d₀ q hd cut smooth a ha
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


omit [NeZero n] in
/-- The requested relaxed Theorem 4.4 with no remaining analytic premises. -/
theorem theorem44 (P:RowLaw p) (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η<1/2):
    RelaxedTwoRun P η:=by
  obtain ⟨C,cp,bd⟩:=same_sample_pointwise P std hm sp kp up gap bp ru ep eu
  refine ⟨C,cp,?_⟩
  intro n inst
  have a:0≤1+log (n:ℝ):=add_nonneg zero_le_one (log_natCast_nonneg n)
  have h:1+log (n:ℝ)≤logSize n p:=le_add_of_nonneg_right (log_natCast_nonneg p)
  have u:=pow_le_pow_left₀ a h 3
  have g:=pow_le_pow_right₀ (logSize_ge_one n p) (by decide:3≤6)
  rw [div_pow,←pow_mul,←mul_div_assoc]
  exact (bd n).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (u.trans g) cp.le) (sq_nonneg _))

#print axioms same_sample_pointwise
#print axioms theorem44

end SelfNormalized.TwoRunBounds.Pop
end
