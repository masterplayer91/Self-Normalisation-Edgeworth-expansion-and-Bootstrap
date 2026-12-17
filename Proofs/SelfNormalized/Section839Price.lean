import SelfNormalized.Section839Summation
import SelfNormalized.Section839Signed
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

open Response (height wpos)
def sumPrice (κ K η L U C:ℝ):=amp κ η*C*
  ((genBudget K η 1 U + exp (1+U))+2*(1+(paddedCost K η 1 L U+6)))

theorem close_price [NeZero n] [NeZero p] (h:Central P F M κ K η (height η p) s)
    (small:logSize n p^3/n≤1) (ls:l≤s) (lo:s-l≤1/√(logSize 1 p))
    (lb:1≤L) (un:0≤U) (hn:0≤H) (cn:0≤C)
    (bp:0<b) (bu:b≤1) (rn:0≤r) (rp:0≤R)
    {ι:Type*} [Fintype ι] (w:Weights ι p)
    (bb:bill R H r (jointWeights F l L U w) x ≤ b)
    (en:∀J, |signedCorrection P F y s β ν J|≤amp κ η*
      radius C (∑i∈J,feeCol r b x i)*cover (padded F l) U J) :
    |gCorrection P F y s+tCorrection P F y s β ν|≤sumPrice κ K η L U C*√b:=by
  have ln:=zero_le_one.trans lb
  obtain ⟨_,_,dom,ws⟩:=joint_weights w h.law h.fac h.up h.ep h.eu zero_le_one
    h.lower h.upper lo ls ln un
  have nn:=cover_nn (padded_nn F l) un
  have sc(i:ℕ):0≤schedule L 10 i:=by unfold schedule;positivity
  obtain ⟨_,dn,ws'⟩:=fees rn hn rp nn sc ws dom bb
  have gen:=padded_budget un (lower_count h.law h.fac h.up h.ep h.eu zero_le_one
    h.lower h.upper lo ls un)
  rw [←cover_sum] at gen
  rw [←nominal_center small h.law h.kp h.up h.fac]
  exact aggregate lb dn bp bu cn (amp_nn h.kp η) _ nn en gen ws'

def Corrected (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ) (y:Rows n p)
    (s β:ℝ) (ν:ProbabilityMeasure ℝ) (d:Vec p) (l U A C:ℝ) :=
  ∀J, |signedCorrection P F y s β ν J|≤A*radius C (∑i∈J,d i)*cover (padded F l) U J

def Cov (P:ProbabilityMeasure (Vec p)) (x y:Rows n p) (D B M:ℝ):Prop:=
  ∀i j,D^2*(crossTotal (centered y) i j/n-correl P i j)^2 ≤
      productsCoef B M*(colRisk D x i+colRisk D x j)

theorem corrected [NeZero n] [NeZero p] (h:Central P F M κ K η (height η p) s)
    (an:0≤A) (dd:1≤D) (ld:logSize 1 p≤D) (ok:x∉originalBad M D)
    (fit:admissibleFit x y D B) (co:Cov P x y D B M)
    (pe:Paid P F y s β ν D (constants B M A) b) (rb:D^3/n≤b) (ls:l≤s) (wu:Response.weight≤U) :
    Corrected P F y s β ν (feeCol (D^3/(n:ℝ)^2) b x) l U (amp κ η) (constants B M A):=by
  have dp:=zero_lt_one.trans_le dd
  have np:(0:ℝ)<n:=by exact_mod_cast NeZero.pos n
  have bp:0<b:=lt_of_lt_of_le (by positivity) rb
  have dom(i):colRisk D x i≤feeCol (D^3/(n:ℝ)^2) b x i:=by
    unfold colRisk feeCol;rw [add_comm];exact add_le_add le_rfl rb
  have bs(i):b≤feeCol (D^3/(n:ℝ)^2) b x i:=by
    unfold feeCol rowFourth;exact le_add_of_nonneg_left (by positivity)
  exact signed_bound h (columns h.law an dd ok fit dom co) pe bs bp ld ls wu
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
