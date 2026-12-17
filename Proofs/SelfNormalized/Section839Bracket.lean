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

open Response (shellEvent shell_meas)
def mat (F:Matrix (Fin p) (Fin p) ℝ) (J:Finset (Fin p)):=fun i=>F (ordered J i)
def cut (F:Matrix (Fin p) (Fin p) ℝ) (J:Finset (Fin p)) (v:Vec J.card):Set (Vec p):=
  fitFactor (mat F J) ⁻¹' orthant v

def extent (η:ℝ):=1+Response.factor η
theorem extent_one (η:ℝ):1≤extent η:=le_add_of_nonneg_right (zero_le_one.trans (Response.fac_one _))

theorem near_height [NeZero p] (h:Central P F M κ K η (Response.height η p) s)
    (lo:s-1/√(logSize 1 p)≤t) (hi:t≤s+1/√(logSize 1 p)):
    |t|≤extent η*√(logSize 1 p):=by
  have r:1≤√(logSize 1 p):=by simpa using sqrt_le_sqrt (logSize_ge_one 1 p)
  have x:=one_div_le_one_div_of_le zero_lt_one r
  have y:=abs_le.mp h.sq
  unfold Response.height at y
  unfold extent
  rw [add_mul,one_mul]
  exact abs_le.mpr ⟨by linarith only [r,x,lo,y.1],by linarith only [r,x,hi,y.2]⟩

theorem bracket {X:ℝ} (F:Matrix (Fin p) (Fin p) ℝ) (J:Finset (Fin p))
    (rp:0<r) (xn:0≤X) (tl:l≤t) (v:Vec J.card) (vl:∀i,l≤v i)
    (near:∀i,r*|v i-t|≤X):
    let a:=max l (t-X/r)
    let u:=t+X/r
    let A:=mat F J
    a≤t ∧ t≤u ∧ (u-a)*r≤2*X ∧
    shellEvent A u ⊆ cut F J v ∧ cut F J v ⊆ shellEvent A a ∧
    shellEvent A u ⊆ shellEvent A t ∧ shellEvent A t ⊆ shellEvent A a:=by
  intro a u A
  have le:a≤t:=max_le tl (sub_le_self _ (by positivity))
  have tu:t≤u:=le_add_of_nonneg_right (by positivity)
  have w(i):=abs_le.mp ((le_div_iff₀ rp).mpr (show |v i-t| * r≤X by rw [mul_comm];exact near i))
  refine ⟨le,tu,?_,fun z hz i=>le_trans (show v i≤u by unfold u;linarith only [(w i).2])
    (hz i),fun z hz i=>le_trans (show a≤v i from max_le (vl i) (by linarith only [(w i).1]))
    (hz i),fun z hz i=>tu.trans (hz i),fun z hz i=>le.trans (hz i)⟩
  have e:t-X/r≤a:=le_max_right _ _
  have hu:u-a≤2*(X/r):=by unfold u;linarith only [e]
  exact (mul_le_mul_of_nonneg_right hu rp.le).trans_eq
    (by rw [mul_assoc,div_mul_cancel₀ _ rp.ne'])

theorem sandwich {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    {A E S G:Set α} (am:MeasurableSet A) (ae:A⊆E) (eg:E⊆G) (as':A⊆S) (sg:S⊆G)
    (small:μ.real G-μ.real A≤b):
    |μ.real E-μ.real S|≤b ∧ μ.real (E\A)≤b ∧ μ.real (S\A)≤b:=by
  rw [measureReal_diff ae am,measureReal_diff as' am]
  have e:=measureReal_mono eg (μ:=μ)
  have s:=measureReal_mono sg (μ:=μ)
  exact ⟨abs_le.mpr ⟨by linarith only [s,small,measureReal_mono ae (μ:=μ)],
    by linarith only [e,small,measureReal_mono as' (μ:=μ)]⟩,by linarith,by linarith⟩
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
