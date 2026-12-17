import SelfNormalized.Section839TailFouMove
import SelfNormalized.Section839IntWidthGeometry
import SelfNormalized.Section839TailFouClass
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


/-- A single invocation applies to each of the three fitted laws.
The Fourier comparison and the analytic displacement estimate pay for
the same column fees and the same Gaussian covering weights. -/
theorem trial_of_freeze
    (w:Calibrated n P F M κ K η c a s f) (mn:0≤M)
    (wt:boundedWeights ν B) (mm:(∫z,z^3 ∂(ν:Measure ℝ))=1) (bo:1≤B)
    (gp:0<γ) (gap:Gap3 ν γ) (hn:0≤H) (lb:1≤L) (ue:envCap B M κ K η c≤U)
    (sched:minSchedule B M κ (slopeCap κ K η c) γ ((1+Response.factor η)^2) ≤ L)
    (uc:minCover B M κ K (slopeCap κ K η c) γ ((1+Response.factor η)^2) ≤ U)
    (cl:4*widthBudget M κ K η B c (heightCap B M κ K η c) ≤ L)
    (ok:x∉originalBad M (logSize n p))
    (rb:logSize n p^3/n ≤ b) (tiny:16*b≤1)
    (cb:c*heightCap B M κ K η c*√b≤1/2) :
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
    ∀ (y:Rows n p) (α β:ℝ),admissibleFit x y D B → Cov P x y D B M →
      α^2*r≤A → ResponseMatch V P F x y s r α β → Paid P F y s β ν D C b →
    ∀j:ℝ,|j|≤X*√b →
    Local P ν F y s β (impulse V r α x) (halfWidth D (jointCoef M B) (1+|s|) (X*√b) f b x)
      d l (s+j/f) L (2*U):=by
  intro D r l A C X W d V ω bb fr y α β fit co aa hm pa j jl
  intro J ji ne jm adm u hu
  have h:=w.cen
  have dd:=logSize_ge_one n p
  have dp:0<D:=zero_lt_one.trans_le dd
  have bp:0≤b:=(show 0≤D^3/n by positivity).trans rb
  have cn:0≤C:=zero_le_one.trans (coPos ..)
  have xn:0≤X:=size_nn ..
  have wn:0≤W:=zero_le_one.trans (widthBudget_one ..)
  have un:=Response.wpos.trans (wfull (amp_nn h.kp η) cn ue)
  have risk (i:Fin p):colRisk D x i≤d i:=by unfold colRisk d feeCol;linarith only [rb]
  have col:Columns P y D C d:=columns h.law (show 0≤A from sq_nonneg _) dd ok fit risk co
  obtain ⟨zu,du⟩:=admission_limits lb col.dn adm
  have db(i:Fin p):b≤d i:=by unfold d feeCol rowFourth; exact le_add_of_nonneg_left (by positivity)
  have bz:=subset_fee db col.dn ne
  have zn:=bp.trans bz
  obtain ⟨_,rp,rd,_⟩:=w.normalizations
  have ls:l≤s:=sub_le_self _ (by positivity)
  have eq:s-l=1/√r:=sub_sub_cancel _ _
  obtain ⟨_,dom,_,_⟩:=joint_weights V h.law h.fac h.up h.ep h.eu zero_le_one
    h.lower h.upper eq.le ls (zero_le_one.trans lb) un
  let t:=s+j/f
  let v:=shifted J t u
  let z:=halfWidth D (jointCoef M B) (1+|s|) (X*√b) f b x
  obtain ⟨js,tl,th⟩:=calibrated_jump w cb jl
  obtain ⟨hc,hv⟩:=calibrated_size w
  have ht:=hv t tl th
  have vu(i:Fin p):|u i|=|z i|:=by
    rcases hu with hu|hu
    · exact (congrArg (fun w:Vec p=>|w i|) hu).trans (abs_neg (z i))
    · exact congrArg (fun w:Vec p=>|w i|) hu
  have st(i:Fin J.card): l≤v i ∧ v i≤s+1/√r ∧ √r*|v i-t|≤W*(∑a∈J,d a):=by
    have ih:ordered J i ∈ J:=J.orderEmbOfFin_mem rfl i
    have geom:=width_geometry (B:=B) (L:=L) w xn rb x (ordered J i)
    have hit:=(geom.2 (du _ ih) cl cb j jl).2 (u (ordered J i)) (vu _).le
    refine ⟨hit.1,hit.2,?_⟩
    change √r*|t+u (ordered J i)-t| ≤ _
    rw [add_sub_cancel_left,vu]
    exact geom.1.trans (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=d) (fun a _=>col.dn a) ih) wn)
  have po:=tangent_class V h.law mn h.kp bo dd ok fit co sched uc dom hn bb rb tiny
    rp.le rd aa rfl gp gap hm h.fac h.up wt mm ht hc
    (J:=J) (z:=u) (t:=l) (fun i=>(st i).1) (fun i=>hv _ (st i).1 (st i).2.1) ne adm
  have pc:=fr y β col pa J ne bz zu t v js tl th
    (fun i=>(st i).1) (fun i=>(st i).2.1) (fun i=>(st i).2.2)
  refine (abs_sub_le _ _ _).trans ((add_le_add po pc).trans ?_)
  change (∑i∈J,d i)*cover (padded F l) U J+(∑i∈J,d i)*cover (padded F l) U J ≤ _
  rw [←mul_add,←two_mul]
  exact mul_le_mul_of_nonneg_left (doubled_cover (by linarith only [un] : 0≤U) ne) zn

#print axioms trial_of_freeze
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
