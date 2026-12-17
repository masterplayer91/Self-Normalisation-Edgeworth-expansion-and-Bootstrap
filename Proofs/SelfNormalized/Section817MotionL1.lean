import SelfNormalized.Section817MotionSmooth
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open SelfNormalized.Specification (projectedGap)
variable {p k m n:ℕ} {P:ProbabilityMeasure (Vec p)}
variable {M κ U L b ρ W s T v:ℝ} {h:Vec p→ℝ}

def priceL1 (n k:ℕ) (a v T:ℝ) := fitCost k a v (√n) + exp (-(v/4*T^2))*fitIntegral k (v/4)

theorem major_integral {a:ℝ} (ap:0<a) (vp:0<v) (T:ℝ) (n k:ℕ):
    Integrable (major (k:=k) a v T n) ∧
      (∫ξ:EuclideanSpace ℝ (Fin k),major a v T n ξ)≤priceL1 n k a v T := by
  obtain ⟨gi,ge⟩:=fit_gauss_integral k (by positivity:0<v/4)
  obtain ⟨di,de⟩:=fit_delta_L1 k ap vp (√n)
  have h:=gi.const_mul (exp (-(v/4*T^2)))
  refine ⟨di.add h,?_⟩
  unfold major priceL1
  rw [integral_add di h,integral_const_mul,ge]
  exact add_le_add de le_rfl

theorem major_bound (tn:0≤T) (vp:0<v) (b ρ:ℝ) (n:ℕ) (ξ:EuclideanSpace ℝ (Fin k)) :
    (1+energy (fitFreq ξ))^6 * retain b ρ T n (fitFreq ξ) *
      exp (-(2*π^2*v*‖ξ‖^2)) ≤ major (contraction b ρ/2) v T n ξ := by
  unfold major retain
  split
  · apply le_add_of_le_of_nonneg _ (by unfold fitGauss fitAbsorb;positivity)
    simp only [roll,fitDelta,sq_sqrt (Nat.cast_nonneg _),fit_energy,le_refl]
  · next h =>
    rw [mul_one]
    exact le_add_of_nonneg_of_le (by unfold fitDelta;positivity) (high_tail vp ξ (lt_of_not_ge h) tn)

def residual (n:ℕ) (P:ProbabilityMeasure (Vec p)) (h:Vec p→ℝ)
    (J:Fin k ↪ Fin p) (s v:ℝ) (ξ:EuclideanSpace ℝ (Fin k)) :=
  error n P h J s (fitFreq ξ) * exp (-(2*π^2*v*‖ξ‖^2))

theorem residual_meas (n:ℕ) (P:ProbabilityMeasure (Vec p)) (hm:Measurable h)
    (J:Fin k ↪ Fin p) (s v:ℝ) : Measurable (residual n P h J s v) := by
  let a:=fun ξ:EuclideanSpace ℝ (Fin k)=>imagVec (fitFreq ξ)
  let q:=fun ξ:EuclideanSpace ℝ (Fin k)=>imag (coef n p (fitFreq ξ))
  have am:Measurable a:=by unfold a imagVec imag fitFreq;fun_prop
  have qm:Measurable q:=by unfold q imag coef fitFreq;fun_prop
  have w:Measurable (fun z:EuclideanSpace ℝ (Fin k) × Rows n p =>
      rawWave (a z.1) s J z.2):=by
    unfold rawWave tensor F plus Z Dq linearWave quadraticWave correction rawBlockRow;fun_prop
  have w':Measurable (fun z:EuclideanSpace ℝ (Fin k) × Rows n p =>
      observedCF (a z.1) s J z.2):=by
    unfold observedCF observed even tensor F NegF plus minus Z Dq linearWave quadraticWave
      correction rawBlockRow;fun_prop
  have ph:Measurable (fun z:EuclideanSpace ℝ (Fin k) × Rows n p =>
      Complex.exp (q z.1*(offset h z.2:ℂ))):=by unfold offset;fun_prop
  have li:Measurable (fun ξ=>leading n P h (a ξ) s J (q ξ)):=by
    have u:Measurable (fun z:EuclideanSpace ℝ (Fin k) × Vec p =>
        perturb h (q z.1/n) z.2 *Z n (a z.1) J z.2):=by
      unfold perturb Z linearWave rawBlockRow;fun_prop
    have x:Measurable (fun z:EuclideanSpace ℝ (Fin k) × Vec p =>
        F n (a z.1) s J z.2):=by unfold F plus Z Dq linearWave quadraticWave rawBlockRow;fun_prop
    have c:Measurable (fun ξ=>Complex.exp (correction (a ξ) s)):=by unfold correction;fun_prop
    exact c.mul ((measurable_const.mul (u.stronglyMeasurable.integral_prod_right'.measurable)).mul
      ((x.stronglyMeasurable.integral_prod_right'.measurable).pow_const _))
  have both (f:EuclideanSpace ℝ (Fin k)→Rows n p→ℂ)
      (mf:Measurable (fun z:EuclideanSpace ℝ (Fin k) × Rows n p=>f z.1 z.2)):
      Measurable (fun ξ=>(∫x,Complex.exp (q ξ*(offset h x:ℂ))*f ξ x ∂sample P n)-
        ∫x,f ξ x ∂sample P n) :=
    (ph.mul mf).stronglyMeasurable.integral_prod_right'.measurable.sub
      mf.stronglyMeasurable.integral_prod_right'.measurable
  exact ((both (fun ξ x=>observedCF (a ξ) s J x) w').norm.add
    (((both (fun ξ x=>rawWave (a ξ) s J x) w).sub li).norm)).mul
    (show Measurable (fun ξ:EuclideanSpace ℝ (Fin k)=>exp (-(2*π^2*v*‖ξ‖^2))) by fun_prop)


/-- Integrated comparison for both transforms of the observed statistic.
In the one-sided comparison the linear covariance term has been removed.
The two-sided transform needs no such term. -/
theorem integrated [NeZero n] [NeZero p] (nn:4≤n) (data:dataClass P M κ U)
    (cr:projectedGap P m b ρ) (sc:Score P h L) (J:Fin k ↪ Fin p) (kp:0<k) (km:k≤m)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (w:window k n p L b ρ T)
    (wo:1≤W) (ln:0≤L) (mn:0≤M) (sh:|s|≤W*√(logSize n p)) (tn:0≤T) (vp:0<v):
    Integrable (residual n P h J s v) ∧
      (∫ξ,residual n P h J s v ξ) ≤ 4*amount n p k W L M*priceL1 n k (contraction b ρ/2) v T:=by
  have e:=amount_nn (p:=p) (n:=n) k wo ln mn
  obtain ⟨intg,est⟩:=major_integral (by exact half_pos (contraction_pos bp rn ru)) vp T n k
  have g:=intg.const_mul (4*amount n p k W L M)
  have le (ξ:EuclideanSpace ℝ (Fin k)):residual n P h J s v ξ ≤
      4*amount n p k W L M*major (contraction b ρ/2) v T n ξ:=by
    apply (mul_le_mul_of_nonneg_right (controlled nn data cr sc J kp km bp rn ru w wo ln mn sh
      (fitFreq ξ)) (exp_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (major_bound tn vp b ρ n ξ) (by positivity)
  have f:Integrable (residual n P h J s v) := by
    refine g.mono' (residual_meas n P sc.meas J s v).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold residual error;positivity)]
    exact le ξ
  refine ⟨f,(integral_mono f g le).trans ?_⟩
  rw [integral_const_mul];exact mul_le_mul_of_nonneg_left est (by positivity)

end OrdinaryWildThreeHalves.EvenFit.Motion
