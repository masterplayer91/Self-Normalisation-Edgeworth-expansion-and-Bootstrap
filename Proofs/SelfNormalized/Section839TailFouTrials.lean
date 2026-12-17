import SelfNormalized.Section839TailFouTrial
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

variable [NeZero n] [NeZero p]


/-- Both ordinary fits and the displaced fit use the same comparison
constant. The displacement of the third test is exactly the marked
impulse after cancellation of the calibration derivative. -/
theorem trials_of_freeze
    (w:Calibrated n P F M κ K η c a s f) (mn:0≤M)
    (wt:boundedWeights ν B) (mm:(∫z,z^3 ∂(ν:Measure ℝ))=1) (bo:1≤B)
    (gp:0<γ) (gap:Gap3 ν γ) (hn:0≤H) (lb:1≤L) (ue:envCap B M κ K η c≤U)
    (sched:minSchedule B M κ (slopeCap κ K η c) γ ((1+Response.factor η)^2) ≤ L)
    (uc:minCover B M κ K (slopeCap κ K η c) γ ((1+Response.factor η)^2) ≤ U)
    (cl:4*widthBudget M κ K η B c (heightCap B M κ K η c) ≤ L)
    (ok:x∉originalBad M (logSize n p))
    (rb:logSize n p^3/n ≤ b) (tiny:16*b≤1)
    (cb:c*heightCap B M κ K η c*√b≤1/2) (cov:Cov P x x (logSize n p) B M) :
    let D:=logSize n p
    let r:=logSize 1 p
    let l:=s-1/√r
    let A:=slopeCap κ K η c
    let C:=colCap B M κ K η c
    let X:=heightCap B M κ K η c
    let W:=widthBudget M κ K η B c X
    let d:=feeCol (D^3/(n:ℝ)^2) b x
    let V:=responseWeights n P F s r
    let ω:=jointWeights F l L (2*U) V
    bill (D^3/n) H (D^3/(n:ℝ)^2) ω x ≤ b →
    Freeze P F ν n s l b C W (c*X) U d →
    Trials P F ν x s f B M L (2*U) (X*√b) b:=by
  intro D r l A C X W d V ω bb fr
  have trial:=trial_of_freeze w mn wt mm bo gp gap hn lb ue sched uc cl ok rb tiny cb bb fr
  have dd:=logSize_ge_one n p
  have dp:0<D:=zero_lt_one.trans_le dd
  have bp:0≤b:=(show 0≤D^3/n by positivity).trans rb
  have cn:0≤C:=zero_le_one.trans (coPos ..)
  have an:0≤A:=sq_nonneg _
  have h:=w.cen
  have un:=Response.wpos.trans (wfull (amp_nn h.kp η) cn ue)
  obtain ⟨fp,rp,rd,_,_,_,_,_,_,_,aa,_⟩:=w.normalizations
  have ls:l≤s:=sub_le_self _ (by positivity)
  have eq:s-l=1/√r:=sub_sub_cancel _ _
  obtain ⟨_,dom,_,_⟩:=joint_weights V h.law h.fac h.up h.ep h.eu zero_le_one
    h.lower h.upper eq.le ls (zero_le_one.trans lb) un
  have pay:=paid wt bo dd hn rp rd dom bb tiny aa bp M
  have zero:impulse V r 0 x=fun _=>0:=by funext v; simp [impulse,markTerm]
  have plain (y:Rows n p) (fit:admissibleFit x y D B) (co:Cov P x y D B M):=
    trial y 0 0 fit co (by simpa using an) (zero_response V) (free cn bp)
  have moved:=trial x (f⁻¹*responseScale n P F s r) f⁻¹ (Or.inl rfl) cov aa
    (effective_match rp f⁻¹ s x P F) pay
  refine ⟨?_,?_,?_⟩
  · have q:=plain x (Or.inl rfl) cov
    rw [zero] at q
    exact q
  · intro v hv co _
    have q:=plain _ (fit_draw hv) co
    rw [zero] at q
    exact q
  · have id:(fun v=>f*impulse V r (f⁻¹*responseScale n P F s r) x v/f) =
        impulse V r (f⁻¹*responseScale n P F s r) x:=by
      funext v
      exact mul_div_cancel_left₀ _ fp.ne'
    exact id.symm ▸ moved

#print axioms trials_of_freeze
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
