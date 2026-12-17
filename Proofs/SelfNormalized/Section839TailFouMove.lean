import SelfNormalized.Section839Endpoints
import SelfNormalized.Section839FreezeDef
import SelfNormalized.Section839TailFouConstants
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Refit (Gap3 approximation)
open Response (Central Window Calibrated)
set_option maxHeartbeats 5700000
variable {k n p m : ℕ} {B M κ U c t s L b q a D K r H η β A C f l α X γ W : ℝ}
variable {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d z u : Fin p → ℝ}


/-- Admission controls both each column and their total charge. -/
theorem admission_limits (lb:1≤L) (dn:∀i,0≤d i) (ok:admissible (schedule L 10) d J):
    (∑ i ∈ J,d i) ≤ 1 ∧ ∀i∈J, d i ≤ 1/L:=by
  have lp:=zero_lt_one.trans_le lb
  have fo:1≤1+(J.card:ℝ):=le_add_of_nonneg_right (by positivity)
  have pr:L≤schedule L 10 J.card:=le_mul_of_one_le_right lp.le (one_le_pow₀ fo)
  have ci:(J.card:ℝ) ≤ schedule L 10 J.card:=
    (le_add_of_nonneg_left zero_le_one).trans
      ((le_self_pow₀ fo (by decide:10≠0)).trans (le_mul_of_one_le_left (by positivity) lb))
  constructor
  · have hi:=sum_le_sum (s:=J) (fun i hi=>ok i hi)
    rw [←mul_sum,sum_const,nsmul_eq_mul,mul_one] at hi
    exact (le_of_mul_le_mul_left (hi.trans (by rw [mul_one];exact ci)) (lp.trans_le pr))
  · intro i hi
    exact (le_div_iff₀' lp).mpr ((mul_le_mul_of_nonneg_right pr (dn i)).trans (ok i hi))

variable [NeZero p] [NeZero n]

theorem calibrated_jump (w:Calibrated n P F M κ K η c a s f)
    (tiny:c*X*√b≤1/2) {j:ℝ} (jl:|j|≤X*√b):
    let r:=logSize 1 p
    let t:=s+j/f
    |t-s| *√r≤c*X*√b ∧ s-1/√r≤t ∧ t≤s+1/√r:=by
  intro r t
  have rp:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one 1 p))
  have cm:√r≤f*c:=(div_le_iff₀ w.cp).mp w.lower
  have fp:=w.fp
  have jl':|t-s| *√r≤c*X*√b:=by
    unfold t
    rw [add_sub_cancel_left,abs_div,abs_of_pos fp]
    apply (mul_le_mul_of_nonneg_left cm (by positivity:0≤|j|/f)).trans
    rw [←mul_assoc,div_mul_cancel₀ _ fp.ne',mul_comm |j|,mul_assoc]
    exact mul_le_mul_of_nonneg_left jl w.cp.le
  have hi:=abs_le.mp ((le_div_iff₀ rp).mpr (jl'.trans (tiny.trans (by norm_num : (1:ℝ)/2 ≤ 1))))
  exact ⟨jl',by linarith only [hi.1],by linarith only [hi.2]⟩

theorem calibrated_size (w:Calibrated n P F M κ K η c a s f) :
    let r:=logSize 1 p
    let h₀:=(1+Response.factor η)*√(logSize n p)
    h₀^2≤(1+Response.factor η)^2*logSize n p ∧
    ∀v:ℝ,s-1/√r≤v → v≤s+1/√r → |v| ≤ h₀:=by
  intro r h₀
  have dn:=logSize_ge_one n p
  have rp:1≤√r:=by simpa using sqrt_le_sqrt (logSize_ge_one 1 p)
  have dp:1≤√(logSize n p):=by simpa using sqrt_le_sqrt dn
  have es:1/√r≤1:=(div_le_one (zero_lt_one.trans_le rp)).mpr rp
  have cap:|s|≤Response.factor η*√(logSize n p):=w.cen.sq.trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Response.log_mono n p))
      (zero_le_one.trans (Response.fac_one _)))
  constructor
  · unfold h₀
    rw [mul_pow,sq_sqrt (zero_le_one.trans dn)]
  intro v vl vu
  unfold h₀
  rw [add_mul,one_mul,abs_le]
  exact ⟨by linarith only [dp,es,vl,(abs_le.mp cap).1],
    by linarith only [dp,es,vu,(abs_le.mp cap).2]⟩

end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
