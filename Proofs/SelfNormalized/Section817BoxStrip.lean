import SelfNormalized.Section817BoxNoise
import SelfNormalized.Section817FitNoise
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open SelfNormalized.Specification (projectedGap)
variable {k p n m:ℕ} {P:ProbabilityMeasure (Vec p)}
variable {L b ρ s d:ℝ} {h:Vec p→ℝ}

def base (n:ℕ) (J:Fin k→Fin p) (s:ℝ):=trial J s (fun _:Rows n p=>0)

theorem base_cf [NeZero n] (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p) (s:ℝ)
    (j:Fin k) (u:ℝ):
    charFun ((draw P n).map (fun z=>base n J s z j)) u=
      ∫x,observedCF (imagVec (fitAxis j u)) s J x ∂sample P n := by
  have hm:Measurable (fun z=>base n J s z j):=
    (measurable_pi_apply j).comp (trial_meas J s measurable_const)
  have id:=mixture_eq (n:=n) P J s (R:=fun _=>0) measurable_const
    (b:=imagVec (fitAxis j u)) (fun _=>imag_re _)
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] at id
  rw [charFun_apply_real,integral_map hm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop),←id]
  unfold draw
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,←integral_smul]
  apply integral_congr_ae
  filter_upwards with w
  simp [base,imagVec,imag,fitAxis,apply_ite Complex.ofReal,mul_ite,ite_mul,Complex.real_smul,one_div]
  ring_nf

theorem base_decay [NeZero n] (nn:4≤n) (cr:projectedGap P m b ρ)
    (sc:Score P h L) (J:Fin k ↪ Fin p) (kp:0<k) (km:k≤m)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (s:ℝ) (j:Fin k) (u:ℝ):
    ‖charFun ((draw P n).map (fun z=>base n J s z j)) u‖≤
      exp (-(contraction b ρ/2)*min (u^2) n):=by
  let t:=fitAxis j u
  have im:∀l,(imagVec t l).re=0:=fun _=>imag_re _
  let f:=F n (imagVec t) s J
  let g:=NegF n (imagVec t) s J
  let R:=fadeRow n P h (imagVec t) s J (imag 0)
  have fb(y):‖f y‖≤1:=(obs_norm n im s J y).1
  have gb(y):‖g y‖≤1:=(obs_norm n im s J y).2
  have um:∀y,(perturb h (imag 0/n) y).re=0:=(perturb_score sc (phase_im (imag_re 0) n)).2.1
  have a:R≤1:=attenuation_le _ fb gb um
  have z:0≤R:=attenuation_nn ..
  have q:R^n ≤roll b ρ n t:=(pow_le_pow_of_le_one z a (Nat.sub_le n 2)).trans
    (damping nn cr sc J kp km s t bp rn ru (band_zero n ru t L b)).1
  have ef:‖mean P f‖≤R:=le_max_of_le_left (le_max_left ..)
  have eg:‖mean P g‖≤R:=le_max_of_le_left (le_max_right ..)
  have eq:energy t=u^2:=by simp [t,energy,fitAxis,ite_pow]
  rw [base_cf]
  unfold observedCF
  rw [integral_const_mul,norm_mul,correction_unit im,one_mul]
  have m0:=obs_meas n (imagVec t) s J
  rw [averaged n P m0.1 fb m0.2 gb]
  refine (even_cap ((norm_pow ..).le.trans (pow_le_pow_left₀ (norm_nonneg _) ef n))
    ((norm_pow ..).le.trans (pow_le_pow_left₀ (norm_nonneg _) eg n))).trans (q.trans_eq ?_)
  rw [roll,eq,min_comm,neg_mul]

def strip (b ρ d:ℝ) (n:ℕ):=exp (1/2) *
    ((√(2*π))⁻¹ * (d*√(π/(contraction b ρ/2))) + exp (-(contraction b ρ/2)*n))

theorem base_strip [NeZero n] (nn:4≤n) (cr:projectedGap P m b ρ)
    (sc:Score P h L) (J:Fin k ↪ Fin p) (kp:0<k) (km:k≤m)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (s:ℝ) (j:Fin k) (u:ℝ) (dp:0<d):
    (draw P n).real {z| |base n J s z j-u|≤d} ≤ strip b ρ d n:=by
  have hm:Measurable (fun z=>base n J s z j):=
    (measurable_pi_apply j).comp (trial_meas J s measurable_const)
  letI:IsProbabilityMeasure ((draw P n).map (fun z=>base n J s z j)):=
    isProbabilityMeasure_map hm.aemeasurable
  have e:=SelfNormalized.WildFourier.interval_from_fourier_plateau _
    (half_pos (contraction_pos bp rn ru)) (base_decay nn cr sc J kp km bp rn ru s j) u d dp
  rw [map_measureReal_apply hm (by apply measurableSet_le <;>fun_prop)] at e
  exact e

end OrdinaryWildThreeHalves.EvenFit.Motion
