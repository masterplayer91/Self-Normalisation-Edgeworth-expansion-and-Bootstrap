import SelfNormalized.Section817MotionBound
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open SelfNormalized.Specification (projectedGap)
variable {p k m n:ℕ} {P:ProbabilityMeasure (Vec p)}
variable {M κ U L b ρ W s T v:ℝ} {h:Vec p→ℝ}

def error (n:ℕ) (P:ProbabilityMeasure (Vec p)) (h:Vec p→ℝ)
    (J:Fin k ↪ Fin p) (s:ℝ) (t:Vec k) :=
  ‖change n P h (imagVec t) s J (imag (coef n p t))‖ +
    ‖remainder n P h (imagVec t) s J (imag (coef n p t))‖

def retain (b ρ T:ℝ) (n:ℕ) (t:Vec k) := if √(energy t)≤T then roll b ρ n t else 1

theorem controlled [NeZero n] [NeZero p] (nn:4≤n) (data:dataClass P M κ U)
    (cr:projectedGap P m b ρ) (sc:Score P h L) (J:Fin k ↪ Fin p) (kp:0<k) (km:k≤m)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (w:window k n p L b ρ T)
    (wo:1≤W) (ln:0≤L) (mn:0≤M) (sh:|s|≤W*√(logSize n p)) (t:Vec k) :
    error n P h J s t ≤ (4*amount n p k W L M)*((1+energy t)^6 * retain b ρ T n t) := by
  let a:=imag (coef n p t)
  let u:=perturb h (a/n)
  let f:=F n (imagVec t) s J
  have im:∀j,(imagVec t j).re=0:=fun j=>imag_re _
  have ia:a.re=0:=imag_re _
  have iu:∀y,(u y).re=0:=(perturb_score sc (phase_im ia n)).2.1
  have fb(y):‖f y‖≤1:=(obs_norm n im s J y).1
  have gb(y):‖NegF n (imagVec t) s J y‖≤1:=(obs_norm n im s J y).2
  have both: fadeRow n P h (imagVec t) s J a^(n-2) ≤ retain b ρ T n t ∧
      envelope P f u^(n-2) ≤ retain b ρ T n t:=by
    unfold retain
    split
    · next e=>exact damping nn cr sc J kp km s t bp rn ru (band_of_window t bp ln w e)
    · have eu:envelope P f u ≤ 1:=max_le (unit_int _ _ fb)
        (unit_int _ _ (fun y=>(mod_norm u f iu y).le.trans (fb y)))
      exact ⟨pow_le_one₀ (attenuation_nn ..) (attenuation_le P fb gb iu),
        pow_le_one₀ (le_max_of_le_left (norm_nonneg _)) eu⟩
  have an:=amount_nn (n:=n) (p:=p) k wo ln mn
  have e:=energy_price (n:=n) (p:=p) t wo ln mn sh
  have q:=moved_cf (n:=n) data sc mn ln im s J ia
  have v₀:=one_cf (n:=n) data sc mn ln im s J ia
  have pn:0≤fadeRow n P h (imagVec t) s J a:=attenuation_nn ..
  have en:0≤envelope P f u:=le_max_of_le_left (norm_nonneg _)
  have u1:=q.trans (mul_le_mul e both.1 (pow_nonneg pn _) (by positivity))
  have u2:=v₀.trans (mul_le_mul (mul_le_mul_of_nonneg_left e (by norm_num)) both.2
    (pow_nonneg en _) (by positivity))
  exact (add_le_add u1 u2).trans_eq (by ring)

def major (a v T:ℝ) (n:ℕ) (ξ:EuclideanSpace ℝ (Fin k)) :=
  fitDelta a (√n) ξ * exp (-(2*π^2*v*‖ξ‖^2)) +
    exp (-(v/4*T^2))*fitGauss (v/4) ξ

theorem high_tail (vp:0<v) (ξ:EuclideanSpace ℝ (Fin k)) (lt:T<√(energy (fitFreq ξ))) (tn:0≤T) :
    (1+energy (fitFreq ξ))^6 * exp (-(2*π^2*v*‖ξ‖^2)) ≤
      exp (-(v/4*T^2))*fitGauss (v/4) ξ:=by
  let E:=energy (fitFreq ξ)
  have ep:0≤E:=e_non _
  have t2:T^2≤E:=(pow_le_pow_left₀ tn lt.le 2).trans_eq (sq_sqrt ep)
  have ex:2*π^2*v*‖ξ‖^2=v/4*E+v/4*E:=by unfold E;rw [fit_energy];ring
  have vp':0<v/4:=by positivity
  have lo:=fit_absorb vp' ep
  rw [ex,neg_add,exp_add,mul_left_comm]
  have q:=exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left t2 vp'.le))
  refine mul_le_mul q (lo.trans_eq ?_) (by positivity) (exp_nonneg _)
  unfold E fitGauss fitRate
  rw [fit_energy,mul_assoc (v/4/2)]

end OrdinaryWildThreeHalves.EvenFit.Motion
