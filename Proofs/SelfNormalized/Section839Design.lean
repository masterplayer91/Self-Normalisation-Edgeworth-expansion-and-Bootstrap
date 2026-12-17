import SelfNormalized.Section839Fixed
import SelfNormalized.Section839Scale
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

open Response (slopeCost log_mono rootCost windowCost)
def slopeCap (κ K η c:ℝ) := slopeCost κ K η c ^ 2
def colCap (B M κ K η c:ℝ):=constants B M (slopeCap κ K η c)
def heightCap (B M κ K η c:ℝ):=
  size (rootCost M κ K η c) (sumPrice κ K η 1 Response.weight (colCap B M κ K η c))
    (windowCost κ K η B (slopeCap κ K η c))

theorem coPos (B M κ K η c:ℝ):1≤colCap B M κ K η c:=
  (constants_bound B M (sq_nonneg _)).1

theorem design [NeZero n] [NeZero p] (w:Calibrated n P F M κ K η c a s f)
    (wt:boundedWeights ν B) (bo:1≤B) (hn:0≤H) (lb:1≤L)
    (ls:l≤s) (lo:s-l≤1/√(logSize 1 p)) (wu:Response.weight≤U)
    (small:logSize n p^3/n≤1) :
    let D:=logSize n p
    let R:=D^3/n
    let r:=D^3/(n:ℝ)^2
    let W:=responseWeights n P F s (logSize 1 p)
    let ω:=jointWeights F l L U W
    let C:=colCap B M κ K η c
    let T:=sumPrice κ K η 1 Response.weight C
    ∀ x:Rows n p, x∉originalBad M D → R≤b → 16*b≤1 →
    bill R H r ω x ≤ b → Cov P x x D B M →
    let d:=feeCol r b x
    (∀i,0≤d i) ∧
    |gCorrection P F x s|≤T*√b ∧
    |gCorrection P F x s+tCorrection P F x s f⁻¹ ν|≤T*√b ∧
    Corrected P F x s f⁻¹ ν d l Response.weight (amp κ η) C ∧
    ∀y, admissibleFit x y D B → Cov P x y D B M →
      Corrected P F y s 0 ν d l Response.weight (amp κ η) C:=by
  intro D R r W ω C T x ok rb tiny bb co d
  have h:=w.cen
  have dd:=logSize_ge_one n p
  have dp:0<D:=zero_lt_one.trans_le dd
  have np:(0:ℝ)<n:=by exact_mod_cast NeZero.pos n
  have rr:0<R:=by unfold R;positivity
  have rn:0≤r:=by unfold r;positivity
  have bp:=rr.trans_le rb
  have cn:0≤C:=zero_le_one.trans (coPos ..)
  have an:0≤slopeCap κ K η c:=sq_nonneg _
  have dn(i):0≤d i:=by unfold d feeCol rowFourth;positivity
  have un:=Response.wpos.trans wu
  obtain ⟨_,dom,_,_⟩:=joint_weights W h.law h.fac h.up h.ep h.eu zero_le_one
    h.lower h.upper lo ls (zero_le_one.trans lb) un
  obtain ⟨_,rp,rd,_,_,_,_,_,_,_,aa,_⟩:=w.normalizations
  have pay:=paid wt bo dd hn rp rd dom bb tiny aa bp.le M
  have moved(v:ℝ)(wv:Response.weight≤v):Corrected P F x s f⁻¹ ν d l v (amp κ η) C:=
    corrected h an dd rd ok (Or.inl rfl) co pay rb ls wv
  have ordinary(v:ℝ)(wv:Response.weight≤v) (y:Rows n p) (fit:admissibleFit x y D B)
      (cov:Cov P x y D B M):Corrected P F y s 0 ν d l v (amp κ η) C:=
    corrected h an dd rd ok fit cov (free cn bp.le) rb ls wv
  have low:=(reduced_bill hn rn lb wu W F x l R).trans bb
  have total (β:ℝ) (en:Corrected P F x s β ν d l Response.weight (amp κ η) C):
      |gCorrection P F x s+tCorrection P F x s β ν|≤T*√b:=
    close_price h small ls lo le_rfl Response.wpos hn cn bp (by linarith) rn rr.le W low en
  have z:=total 0 (ordinary _ le_rfl x (Or.inl rfl) co)
  simp only [tCorrection,rowPay,zero_mul,mul_zero,sum_const_zero,add_zero] at z
  exact ⟨dn,z,total f⁻¹ (moved _ le_rfl),moved _ le_rfl,ordinary _ le_rfl⟩
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
