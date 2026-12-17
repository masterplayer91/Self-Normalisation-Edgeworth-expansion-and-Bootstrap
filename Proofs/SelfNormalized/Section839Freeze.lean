import SelfNormalized.Section839Shift
import SelfNormalized.Section839Transport
import SelfNormalized.Section839Range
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

open EvenFit.One.Refit (density approximation density_mem)
open Response (double_price shellEvent)
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ}
variable {I:Fin k ↪ Fin p}

set_option maxHeartbeats 6500000
def transportBase (κ η C W X:ℝ):=
  (1+(gain κ η*W+4*layerCost κ (extent η)*C*((1+gain κ η*(W+X))+X)))*
    Response.weight^2

theorem freeze [NeZero n] [NeZero p] (h:Central P F M κ K η (Response.height η p) s)
    {X W:ℝ} (xn:0≤X) (wn:0≤W) (eq:l=s-1/√(logSize 1 p))
    (bu:transportBase κ η C W X≤U) (rb:logSize n p^3/n≤b) (d:Vec p) (ν:ProbabilityMeasure ℝ):
    Freeze P F ν n s l b C W X U d:=by
  unfold Freeze
  intro D r y β col pe J jn z bz zu t v near tl th vl _vh tv
  let A:=mat F J
  let V:=dual P F J
  let E:=cut F J v
  let S:=shellEvent A s
  let μ:=joint (padded F l) J
  let q:=extent η
  let G:=gain κ η
  let T:=layerCost κ q
  let m:=1+G*(W+X)
  let Z:=m*√z*cover (padded F l) Response.weight J
  let u:=Response.weight^J.card
  have qo:1≤q:=extent_one η
  have gn:0≤G:=gain_nn h.kp η
  have tn:0≤T:=layer_nn h.kp qo
  have mo:1≤m:=le_add_of_nonneg_right (by positivity)
  have mp:=zero_lt_one.trans_le mo
  have cn:0≤C:=zero_le_one.trans col.co
  have mn:0≤μ:=joint_nn (padded_nn _ _) _
  have uo:1≤u:=one_le_pow₀ wbase
  have ro:1≤√r:=by simpa [r] using sqrt_le_sqrt (logSize_ge_one 1 p)
  have dp:=zero_lt_one.trans_le col.dd
  have np:(0:ℝ)<n:=by exact_mod_cast NeZero.pos n
  have zp:0<z:=lt_of_lt_of_le (show 0<D^3/n by positivity) (rb.trans bz)
  have nn:=cover_nn (padded_nn F l) Response.wpos J
  have ji(i):d (ordered J i)≤z:=local_coord (J:=J) col i
  have en:∀j,OrdinaryWildThreeHalves.energy (V j)≤1/κ:=
    Response.fit_dual_energy h.law h.kp h.up _ _ (fun i j=>h.fac _ _)
  have sl:l≤s:=eq.le.trans (sub_le_self _ (by positivity))
  have sh:s≤s+1/√r:=le_add_of_nonneg_right (by positivity)
  have hi:|t|≤q*√D:=(near_height h (eq.symm.le.trans tl) th).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Response.log_mono n p)) (zero_le_one.trans qo))
  have r₁:=local_band h eq J (mul_nonneg wn zp.le) tl th v vl tv
  obtain ⟨ts,vs⟩:=near_scale zp.le zu bz wn xn ro near v tv
  obtain ⟨_,am,ea,sa,em,ss⟩:=local_band h eq J (show 0≤(W+X)*√z by positivity) sl sh v vl vs
  have le : G*((W+X)*√z)*cover (padded F l) Response.weight J ≤ Z:=by
    unfold Z m
    exact mul_le_mul_of_nonneg_right (by linarith only [sqrt_nonneg z]) nn
  have slab (E':Set (Vec p)) (ee:(fitStd p).real E'≤Z) :
      |rem P F (ordered J) y s β ν V t E'|≤T*radius C z*(u*Z):=
    rem_bound h.kp en col pe rfl bz zp ji qo hi (cover_floor J l F mo (rb.trans bz)) ee
  have pm:(1/(p:ℝ))^J.card/(n:ℝ)≤μ:=
    (div_le_self (by positivity) (by exact_mod_cast NeZero.pos n)).trans (reserve_bound l F J)
  have hm:(fitStd p).real S≤μ:=by
    have m₀:(fitStd p).real S=upperIntersection F J s:=base_mass h.law h.kp h.up h.fac J s
    rw [m₀]
    have a:=(le_abs_self _).trans (upper_cover (F:=F) (J:=J) le_rfl sl)
    simpa [cover,μ] using a
  have unit (a:ℝ) (au:|a|≤1):
      |rem P F (ordered J) y s β ν V a S|≤T*radius C z*(u*μ):=
    rem_bound h.kp en col pe rfl bz zp ji qo
      (au.trans (one_le_mul_of_one_le_of_one_le qo
        (by simpa using sqrt_le_sqrt col.dd))) pm hm
  have moved:=transport am ea sa (em.trans le) (ss.trans le) slab
    (unit 0 (by simp)) (unit 1 (by simp))
  refine (shifted_bound h jn v t y β ν).trans ((add_le_add r₁.1 moved).trans ?_)
  have f:=fold_price gn xn tn wn cn (zero_le_one.trans mo) mn uo zp.le zu ts
  refine f.trans (mul_le_mul_of_nonneg_left ?_ zp.le)
  exact absorb_price mn (by positivity : 0≤G*W+4*T*C*(m+X)) wbase (card_pos.mpr jn) bu

#print axioms freeze
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
