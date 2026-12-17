import SelfNormalized.Section840Remove
import SelfNormalized.Section840CoreRaw
import SelfNormalized.Section840ChooseMerge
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
set_option maxHeartbeats 6000000

open EvenFit.Motion (noiseCost var_pos)
open Base (sample)
theorem retained_upper [NeZero n] [NeZero p] {u ρ:ℝ}
    (h:Central P F M κ K η b s) (mn:0≤M)
    (hy:HasScore (P:Measure (Vec p)) Y L) (ln:0≤L) (hn:0≤H)
    (sc:Motion.Score P (Strip.scaled n g Y) (H^2*L))
    (qo:1≤q) (hi:|s|≤q*√(logSize n p)) (gb:|g|≤H*√(logSize n p))
    (gap:Strip.projectedGap P (order n) u ρ) (gu:0<u) (gr:0≤ρ) (ru:ρ<1)
    (zn:0≤z) (rp:0<r) (jn:J.Nonempty)
    (G:OneBudget n p J.card (order n) s (Signed.height n p r) r (H^2*L) M κ K u ρ)
    (fee:G.value≤5*z^J.card):
    |(sample P n).real {x|J⊆Strip.tangentRetained (Strip.scaled n g Y) r s x} -
      (upperIntersection F J s + movedCorrection n P F s g Y J)|≤
      200*polynomialPrice κ q M H L * hdRate n p * cover (padded F s) ((1+z)*Response.weight) J:=by
  haveI:NeZero J.card:=⟨jn.card_pos.ne'⟩
  let I:=ordered J
  let A:=mat F J
  let d:=Signed.step n p J.card (H^2*L) ρ
  let v:=jitterV n p J.card (H^2*L) ρ
  let m:=Signed.reference P I s
  let μ:=20*(1+z)^J.card*hdRate n p*joint (padded F s) J
  have sn:0≤H^2*L:=by positivity
  have vp:v≠0:=var_pos (zero_lt_one.trans_le (logSize_ge_one n p)) sn (slack_range gr ru).2
  have dn:0≤d:=sqrt_nonneg _
  have fac:∀i j,(∑l,A i l*A j l)=pop I P i j:=fun _ _=>h.fac _ _
  have eq:upperIntersection F J s=m:=population_intersection_precision P h.law h.kp h.up F h.fac J s
  have nn:0≤m:=eq ▸ (show 0≤upperIntersection F J s from measureReal_nonneg)
  have mp:m≤joint (padded F s) J:=eq ▸
    (le_add_of_nonneg_right (show 0≤reserve J by unfold reserve;positivity)).trans (padded_joint F s J)
  have enum:∀j,j∈J ↔ ∃i,I i=j:=by
    intro j
    change j∈J ↔ j∈Set.range (J.orderEmbOfFin rfl)
    rw [J.range_orderEmbOfFin rfl]
    rfl
  have pn:0≤noiseCost J.card v d:=by unfold noiseCost;positivity
  obtain ⟨gn,_,mv,nc⟩:=G.control h.kp h.up sn mn gr ru
  let X:=Signed.observed n P I (Strip.scaled n g Y) (Signed.height n p r) (Signed.ceiling n p r) s
  let T:=upperIntersection F J s + movedCorrection n P F s g Y J
  obtain ⟨floor,room,finish⟩:=combine_rates (n:=n) (a:=X) (b:=T) J zn weight_one
    (poly_one h.kp qo mn hn ln) nn mp (mul_nonneg gn (sq_nonneg _))
    (mul_le_mul_of_nonneg_right fee (sq_nonneg _)) pn nc
  have hm:(fitStd p).real (Signed.band (fitFactor A) s d)≤μ:=
    (band_mass h.law h.kp h.up I A fac dn G.sm G.md).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mv (by norm_num : (0:ℝ)≤4)) nn).trans room)
  rw [observed_pattern n P I _ s rp jn enum]
  apply finish
  apply endpoint_pair h.law sc I A fac h.kp h.up sn mn gap gu gr ru G
  · intro t td
    exact begin_end h mn hy ln hn sc qo hi gb G.ru jn vp dn td floor hm
  · intro t td
    rw [←ref_eq h.law h.kp h.up I A fac]
    have inc:=reference_shift h.law h.kp h.up I dn G.sm G.md t
      (td.trans (by change d≤2*d;linarith))
    unfold m at *
    linarith only [(abs_le.mp inc).2,mul_le_mul_of_nonneg_right G.md nn]

#print axioms retained_upper

end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
