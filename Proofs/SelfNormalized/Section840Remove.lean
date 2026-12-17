import SelfNormalized.Section840Deblur
import SelfNormalized.Section840GBand
import SelfNormalized.Section840Integral
import SelfNormalized.Section840SignedHermite
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

open EvenFit.Signed
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ} {Y:Vec p→ℝ} {g:ℝ} {I:Fin k→Fin p}
set_option maxHeartbeats 1400000

open EvenFit.Motion (noiseCost)
open Response (shellEvent)
theorem begin_end [NeZero n] [NeZero p] {v:ℝ≥0} {d:ℝ}
    (h:Central P F M κ K η b s) (mn:0≤M)
    (hy:HasScore (P:Measure (Vec p)) Y L) (ln:0≤L) (hn:0≤H)
    (sc:Motion.Score P (Strip.scaled n g Y) (H^2*L))
    (qo:1≤q) (hi:|s|≤q*√(logSize n p)) (gb:|g|≤H*√(logSize n p))
    (sm:rate n p≤1) (jn:J.Nonempty) (vp:v≠0) (dn:0≤d) (td:|t-s|≤d)
    (mp:(1/(p:ℝ))^J.card/(n:ℝ)≤μ)
    (hm:(fitStd p).real (Signed.band (fitFactor (mat F J)) s d)≤μ):
    let C:=polynomialPrice κ q M H L
    |tiltOrthant n P (ordered J) (mat F J) s (Strip.scaled n g Y) v (flatCut t)-
     (upperIntersection F J s + movedCorrection n P F s g Y J)|≤
     2*(C*Response.weight^J.card)*μ+noiseCost J.card v d*(2*(C*Response.weight^J.card)*1):=by
  intro C
  let A:=mat F J
  let I:=ordered J
  let V:=dual P F J
  let f:=predictionDensity n P V I s g Y
  let Z:=fitFactor A
  have en:∀j,OrdinaryWildThreeHalves.energy (V j)≤1/κ:=
    Response.fit_dual_energy h.law h.kp h.up A I (fun _ _=>h.fac _ _)
  have fe:scoreDensity n P I V s (Strip.scaled n g Y)=f:=means h.law hy V I s g
  have fm:Measurable f:=by rw [←fe];exact (score_rep h.law sc V I s).meas
  have ji:=(row_joint h.law hy V I s g).real Set.univ
  rw [Measure.restrict_univ] at ji
  have fi:Integrable f (fitStd p):=(integrable_const (1:ℝ)).add (ji.integral_prod_right.div_const (√n))
  have zm:Measurable Z:=by unfold Z fitFactor;fun_prop
  have kb:=deblur Z zm vp dn td f fm fi
  have bm:(∫w in Signed.band Z s d,|f w| ∂fitStd p)≤2*(C*Response.weight^J.card)*μ:=by
    rw [mul_assoc 2]
    refine absolute_mass fm fi (band_meas Z zm ..) (fun S sub=>?_)
    exact window_eval (V:=V) (E:=S) h.law h.kp mn hy ln en qo hi hn gb sm mp ((measureReal_mono sub).trans hm) I
  have un:(1/(p:ℝ))^J.card/(n:ℝ)≤1:=by
    have po:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
    have no:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
    exact div_le_one_of_le₀ ((pow_le_one₀ (by positivity) (div_le_one_of_le₀ po (by positivity))).trans no) (by positivity)
  have um:(∫w,|f w| ∂fitStd p)≤2*(C*Response.weight^J.card)*1:=by
    rw [←setIntegral_univ,mul_assoc 2]
    refine absolute_mass fm fi MeasurableSet.univ (fun S _=>?_)
    exact window_eval (V:=V) (E:=S) h.law h.kp mn hy ln en qo hi hn gb sm un measureReal_le_one I
  have eq:(∫w in {w|∀j,s≤Z w j},f w ∂fitStd p)=upperIntersection F J s + movedCorrection n P F s g Y J:=
    prediction_mass h hy jn n g
  change |(∫y in orthant (flatCut t),Section811.smDens (fitStd p) f Z v y) -
    (∫w in {w|∀j,s≤Z w j},f w ∂fitStd p)|≤_ at kb
  rw [eq] at kb
  change |(∫y in orthant (flatCut t),Section811.smDens (fitStd p)
    (scoreDensity n P I V s (Strip.scaled n g Y)) Z v y)-_|≤_
  rw [fe]
  exact kb.trans (add_le_add bm (mul_le_mul_of_nonneg_left um (by unfold noiseCost;positivity)))

end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
