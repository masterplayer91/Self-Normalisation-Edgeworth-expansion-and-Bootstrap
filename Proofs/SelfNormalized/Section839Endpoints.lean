import SelfNormalized.Section839Design
import SelfNormalized.Section839Local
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

open Response (slopeCost log_mono rootCost windowCost bendCost)
def envCap (B M κ K η c:ℝ):=enlarge (amp κ η) (colCap B M κ K η c)*Response.weight

def Trials (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ) (ν:ProbabilityMeasure ℝ)
    (x:Rows n p) (s f B M L U h b:ℝ):Prop:=
  let D:=logSize n p
  let r:=logSize 1 p
  let W:=responseWeights n P F s r
  let α:=f⁻¹*responseScale n P F s r
  let N:=fun v=>f*impulse W r α x v
  let l:=s-1/√r
  let z:=halfWidth D (jointCoef M B) (1+|s|) h f b x
  let d:=feeCol (D^3/(n:ℝ)^2) b x
  let test:=fun y β ξ=>∀ j:ℝ,|j|≤h → Local P ν F y s β ξ z d l (s+j/f) L U
  test x 0 (fun _=>0) ∧
  (∀v∉refitOut x D B, Cov P x (draw x v) D B M → |N v|≤h/2 →
     test (draw x v) 0 (fun _=>0)) ∧
  test x f⁻¹ (fun v=>N v/f)

theorem endpoints [NeZero n] [NeZero p] (w:Calibrated n P F M κ K η c a s f)
    (mn:0≤M) (lo:2*η≤a) (hi:a≤1-2*η)
    (wt:boundedWeights ν B) (bo:1≤B) (hn:0≤H) (lb:1≤L) (ue:envCap B M κ K η c≤U)
    {charge:ℝ} (cp:0<charge) (ce:charge*√b≤1) (tiny:16*b≤1)
    (small:logSize n p^3/n≤1) :
    let D:=logSize n p
    let R:=D^3/n
    let r₀:=logSize 1 p
    let l:=s-1/√r₀
    let h₀:=1+|s|
    let W:=responseWeights n P F s r₀
    let α:=f⁻¹*responseScale n P F s r₀
    let A:=slopeCap κ K η c
    let ω:=jointWeights F l L (2*U) W
    let X:=heightCap B M κ K η c
    let q:=bendCost κ K η c X
    X*√b≤η → c*X*√b≤1/2 →
    x∉originalBad M D → R≤b → bill R H (D^3/(n:ℝ)^2) ω x≤b → Cov P x x D B M →
    Trials P F ν x s f B M L (2*U) (X*√b) b →
    ∃ h : ℝ, 0 ≤ h ∧ 3*h ≤ 2*f*(s-l) ∧ |s|+h/f ≤ h₀ ∧
        f*(6*√(markCharge B A*b/D)) ≤ h/2 ∧
        let t := tCorrection P F x s f⁻¹ ν
        let u₀ := gaussianMaxCDF F s + gCorrection P F x s
        let N := fun v => f*impulse W r₀ α x v
        let test := fun y ξ z v => IntersectionEstimate ν F y ξ
          (halfWidth D (jointCoef M B) h₀ h f b x)
          (feeCol (D^3/(n:ℝ)^2) b x) (lastIndex (rate n p)) l z L (2*U) v (q*b)
        Scale (2*η) a f u₀ t (charge*b) h ∧
        (∀ j : ℝ, |j| ≤ h → test x (fun _ => 0) (s+j/f) (u₀+j)) ∧
        (∀ v ∉ refitOut x D B, Cov P x (draw x v) D B M → |N v| ≤ h/2 →
          ∀ j : ℝ, |j| ≤ h →
            test (draw x v) (fun _ => 0) (s+j/f)
              (gaussianMaxCDF F s+gCorrection P F (draw x v) s+j)) ∧
        (∀ j : ℝ, |j| ≤ h → test x (fun v => N v/f) (s+j/f) (u₀+j+t)):=by
  intro D R r₀ l h₀ W α A ω X q sh ss ok rb bb co tr
  let C:=colCap B M κ K η c
  have an:0≤A:=sq_nonneg _
  have cn:0≤C:=zero_le_one.trans (coPos ..)
  have wu:=wfull (amp_nn w.cen.kp η) cn ue
  have ls:l≤s:=sub_le_self _ (by positivity)
  have eq:s-l=1/√r₀:=sub_sub_cancel _ _
  have dd:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have np:(0:ℝ)<n:=by exact_mod_cast NeZero.pos n
  have bp:0<b:=lt_of_lt_of_le (show 0<R by unfold R;positivity) rb
  obtain ⟨dn,g,gt,moved,plain⟩:=design w wt bo hn lb ls eq.le wu small x ok rb tiny bb co
  obtain ⟨nn,sl,hh,ma,bend⟩:=calibrated_window w B an bp.le (size_nn ..) (size_ge ..) ss
  refine ⟨X*√b,nn,sl,hh,ma,?_⟩
  intro t u₀ N test
  refine ⟨automatic_scale w.cen.ep lo hi w.fp bp cp ce sh (center_gap w mn rb) g gt,?_,?_,?_⟩
  · intro j hj
    obtain ⟨lj,err⟩:=bend j hj
    apply fitted w.cen small cn lb dn (plain x (Or.inl rfl) co) ue lj _ (tr.1 j hj)
    rw [plain_price_zero]
    unfold u₀
    convert err using 2
    ring
  · intro v hv cov mv j hj
    obtain ⟨lj,err⟩:=bend j hj
    apply fitted w.cen small cn lb dn (plain _ (fit_draw hv) cov) ue lj _ (tr.2.1 v hv cov mv j hj)
    rw [plain_price_zero]
    convert err using 2
    ring
  · intro j hj
    obtain ⟨lj,err⟩:=bend j hj
    apply fitted w.cen small cn lb dn moved ue lj _ (tr.2.2 j hj)
    unfold u₀ t
    convert err using 2
    ring
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
