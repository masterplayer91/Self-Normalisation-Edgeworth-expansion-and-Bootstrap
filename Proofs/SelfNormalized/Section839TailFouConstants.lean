import SelfNormalized.Section838FouCompare
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
open EvenFit (fitDecay)
set_option maxHeartbeats 3000000
variable {B M κ K A C c C₀ H U : ℝ}

def levelRoot (x:ℝ):=1+√|x|
theorem root_lower (x:ℝ):1≤levelRoot x:=le_add_of_nonneg_right (sqrt_nonneg _)
theorem root_upper (x:ℝ):x≤levelRoot x^2:=by
  refine (le_abs_self _).trans ?_
  conv_lhs => rw [←sq_sqrt (abs_nonneg x)]
  exact pow_le_pow_left₀ (sqrt_nonneg _)
    (le_add_of_nonneg_left zero_le_one) _

def contourFactor (κ C₀:ℝ):=
  levelRoot (max C₀ (2*((1/κ)/κ*C₀+1)))

def trialSpace (B κ C₀:ℝ):=6*(B+1)*contourFactor κ C₀

def neededDecay (B κ A C₀:ℝ):=
  24*shrinkPower (exponent κ B A (contourFactor κ C₀))

def cutoffFactor (B κ A c C₀:ℝ):=
  max (2*contourFactor κ C₀)
    (levelRoot (neededDecay B κ A C₀ / fitDecay (exp (-2)*c) κ))

def minSchedule (B M κ A c C₀:ℝ):=
  let C:=productsCoef B M
  let r:=cutoffFactor B κ A c C₀
  let L:=trialSpace B κ C₀
  max (max ((1+2*B)^4*r^4*(16+256*B^4)) (8*C/κ^2)) (max 1 (16*blockCost B C L A))

def minCover (B M κ K A c C₀:ℝ):=
  let C:=productsCoef B M
  let L:=trialSpace B κ C₀
  let price:=4*exp 1*blockCost B C L A
  |inverseBase K κ (exp (-2)*c) ((contourFactor κ C₀)^2) price 1|

theorem schedule_inputs (kp:0<κ) (cp:0<c) (bo:1≤B)
    (sched:minSchedule B M κ A c C₀ ≤ H):
    let C:=productsCoef B M
    let a:=contourFactor κ C₀
    let r:=cutoffFactor B κ A c C₀
    let L:=trialSpace B κ C₀
    (1+2*B)^4*r^4*(16+256*B^4) ≤ H ∧ 8*C ≤ κ^2*H ∧ 0≤L ∧ 1≤H ∧
    16*blockCost B C L A ≤ H ∧ 1≤a ∧ C₀≤a^2 ∧
    2*((1/κ)/κ*C₀+1) ≤ a^2 ∧ 2*a≤r ∧
    24*shrinkPower (exponent κ B A a) ≤ fitDecay (exp (-2)*c) κ*r^2 :=by
  intro C a r L
  have a1:1≤a:=root_lower _
  have a2:max C₀ (2*((1/κ)/κ*C₀+1)) ≤ a^2:=root_upper _
  have an:=zero_le_one.trans a1
  have bn:=zero_le_one.trans bo
  have lp:0≤L:=mul_nonneg (by positivity) an
  obtain ⟨⟨size,cap⟩,⟨hl,large⟩⟩:=show
    ((1+2*B)^4*r^4*(16+256*B^4) ≤ H ∧ 8*C/κ^2 ≤ H) ∧ (1≤H ∧ 16*blockCost B C L A ≤ H)
    from by simpa only [minSchedule,max_le_iff] using sched
  refine ⟨size,(div_le_iff₀' (by positivity)).mp cap,lp,hl,large,a1,(le_max_left ..).trans a2,
    (le_max_right ..).trans a2,le_max_left ..,?_⟩
  have d:0<fitDecay (exp (-2)*c) κ:=by unfold fitDecay EvenFit.decay;positivity
  apply (div_le_iff₀' d).mp
  exact (root_upper _).trans (pow_le_pow_left₀ (zero_le_one.trans (root_lower _))
    (le_max_right ..) _)

theorem cover_raise {p:ℕ} (F:Matrix (Fin p) (Fin p) ℝ) (t:ℝ) (J:Finset (Fin p))
    (hu:|C|≤U) : cover (padded F t) C J ≤ cover (padded F t) U J:=by
  have s: C^J.card ≤ U^J.card :=by
    apply (le_abs_self _).trans
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  exact mul_le_mul_of_nonneg_right s (joint_nn (padded_nn F t) J)
end OrdinaryWildThreeHalves.Calibration.Endpoints
