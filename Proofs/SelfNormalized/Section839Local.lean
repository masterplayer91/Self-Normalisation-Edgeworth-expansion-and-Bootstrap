import SelfNormalized.Section839Major
import SelfNormalized.Section839Price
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

def Local (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (F:Matrix (Fin p) (Fin p) ℝ)
    (y:Rows n p) (s β:ℝ) (ξ:(Fin n→ℝ)→ℝ) (z d:Vec p) (l t L U:ℝ):Prop:=
  let I:=ordinarySet (schedule L 10) d
  ∀ J ⊆ I, J.Nonempty → J.card ≤ lastIndex (rate n p) → admissible (schedule L 10) d J →
    ∀ h : Fin p → ℝ, h = -z ∨ h = z →
      |(Base.sample ν n).real (tangentSet y ξ t h J)-frozen P F y s β t ν J| ≤
        (∑j∈J,d j)*cover (padded F l) U J

theorem fitted [NeZero n] [NeZero p] (h:Central P F M κ K η (Response.height η p) s)
    (small:logSize n p^3/n≤1) (cn:0≤C) (lb:1≤L) (dn:∀i,0≤d i)
    (en:Corrected P F y s β ν d l Response.weight (amp κ η) C)
    (bu:enlarge (amp κ η) C*Response.weight≤U)
    {ξ:(Fin n→ℝ)→ℝ} {v:ℝ} {z:Vec p} (lt:l≤t)
    (center:|gaussianMaxCDF F t+(gCorrection P F y s+tCorrection P F y s β ν)-v|≤q)
    (tests:Local P ν F y s β ξ z d l t L (2*U)) :
    IntersectionEstimate ν F y ξ z d (lastIndex (rate n p)) l t L (2*U) v q:=by
  have bo:1≤U:=(one_le_mul_of_one_le_of_one_le (enlarge_ge (amp_nn h.kp _) cn)
    (show 1≤Response.weight by unfold Response.weight;exact one_le_exp_iff.mpr (by norm_num))).trans bu
  obtain ⟨retain,restore⟩:=enveloped (amp_nn h.kp η) cn dn lb bu en
  refine ⟨signedCorrection P F y s β ν,signed_zero,?_,?_,?_,tests⟩
  · rw [nominal_center small h.law h.kp h.up h.fac];exact center
  · intro J ji
    have e := frozen_major (F:=F) (P:=P) (y:=y) (s:=s) (β:=β) (ν:=ν)
        (J:=J) bo lt (le_refl (1:ℝ)) (by simpa only [one_mul] using retain J ji)
    rw [one_mul] at e
    exact e
  · intro J _
    exact frozen_major bo lt
      (le_add_of_nonneg_right (sum_nonneg (fun i _ => dn i))) (restore J)

theorem fit_draw {v:Fin n→ℝ} (hv:v∉refitOut x D B) : admissibleFit x (draw x v) D B:=by
  have h:v∉fitBad x D B:=fun a=>hv (Or.inl a)
  simp only [fitBad,Set.mem_union,Set.mem_setOf_eq,not_or,not_not] at h
  exact Or.inr ⟨v,h.1,h.2.1,h.2.2,rfl⟩

theorem plain_price_zero (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (s:ℝ) (ν:ProbabilityMeasure ℝ): tCorrection P F x s 0 ν=0:=by
  simp [tCorrection,rowPay]

theorem wbase:1≤Response.weight:=one_le_exp_iff.mpr (by norm_num)
theorem wfull (an:0≤A) (cn:0≤C) (bu:enlarge A C*Response.weight≤U):Response.weight≤2*U:=by
  have q:Response.weight≤U:=(le_mul_of_one_le_left Response.wpos (enlarge_ge an cn)).trans bu
  linarith only [q,wbase]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
