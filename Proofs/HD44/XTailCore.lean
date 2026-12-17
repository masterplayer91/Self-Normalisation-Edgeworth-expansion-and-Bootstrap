import HD44.XTailWaves
import HD44.XGDecay
import HD44.XGExpect
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}

open Winner (dot freq)
open Tilt.Jet (Controlled massFactor massFactor_nn)
open TrialPoly (levelFloor level_pos location_lower)
variable {y s : Vec p} {h : ℝ}

open Osc.Retain
open Uniform.Cubic (signDir prefactor outside outside_meas)
variable {U E N r W Z : ℝ} {u : I → Bool} {v : I → ℝ}

open Tiles (symbolMass fullMass)
variable {Z₀ : ℝ}


theorem eps_sq (n p : ℕ) [NeZero n] [NeZero p] :
    eps n p^2 * eps n p^2 = goalRate n p := by rw [←rate_eq]; ring

theorem eps_sq_le (rs : goalRate n p ≤ 1) : eps n p^2 ≤ 1 := by
  nlinarith only [(eps_sq n p).le.trans rs]

def CoreBounds (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p) (q a U κ Z H W : ℝ)
    (I : Finset (Fin p)) :=
  ∀ u x v, x ∈ innerBall n I H → v ∈ innerBall n I W →
    PairedControl P n F q a U κ Z I u x v ∧
    ‖probeScalar n P F q a I κ u (x,v)‖ ≤ exp (Z*I.card) * eps n p^2

def invCost (Z L W T κ : ℝ) :=
  localPrice Z L W T * √(Real.pi/(κ/4))

theorem invCost_nn (Z L W T κ : ℝ) : 0 ≤ invCost Z L W T κ :=
  mul_nonneg (localPrice_pos ..).le (sqrt_nonneg _)

theorem inside_error (kp : 0 < κ) (law : Laws P M κ K b ρ) (jp : 1 ≤ J)
    (loc : Location n p q T) (ne : I.Nonempty) (room : spatialScale κ H ≤ L)
    (sq : (scaleB n p I.card J q)^2 * ((I.card:ℝ)*Dsize n p) ≤ 1)
    (core : CoreBounds P n F q a U κ Z H W I)
    (u : I → Bool) (hx : x ∈ innerBall n I H) (v : I → ℝ) :
    let θ := canonicalTilt P I (selectSigns I u) κ x
    let σ := scaleB n p I.card J q
    ‖(innerBall n I W).indicator (fun w =>
      Complex.exp (Tiles.prePhase I θ σ w) * pairedWave P n q a U I κ u x w) v -
      (innerBall n I W).indicator (RefWave n P F q a I κ u x) v‖ ≤
      (localPrice Z L W T^I.card * goalRate n p * gaussEnvelope P I κ u x) *
        exp (-(κ/4)*len I v^2) := by
  have gn := goal_pos (n:=n) (p:=p)
  have ln := localPrice_pos Z L W T
  have en : 0 ≤ gaussEnvelope P I κ u x := exp_nonneg _
  dsimp only
  by_cases hi : v ∈ innerBall n I W
  · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi]
    obtain ⟨pc,bd⟩ := core u x v hx hi
    have te := (tilt_admissible kp law room u hx).2.1
    have ph := Tiles.prePhase_exp loc ne jp sq te hi
    have l := smooth_local ne loc.small pc
      (bd.trans (mul_le_of_le_one_right (exp_nonneg _) (eps_sq_le loc.small))) ph
    refine l.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (wave_norm kp law u x v) (by positivity)) gn.le).trans_eq ?_)
    ring
  rw [Set.indicator_of_not_mem hi,Set.indicator_of_not_mem hi,sub_zero,norm_zero]
  positivity

theorem density_error (kp : 0 < κ) (law : Laws P M κ K b ρ) (jp : 1 ≤ J)
    (loc : Location n p q T) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (rn : 0 ≤ R) (room : spatialScale κ H ≤ L)
    (rd : ObservedReady P n q a A R T κ J c L G f)
    (sq : (scaleB n p I.card J q)^2 * ((I.card:ℝ)*Dsize n p) ≤ 1)
    (sl : 1 ≤ scaleB n p I.card J q * (n:ℝ)^2)
    (sub : innerBall n I W ⊆ (Uniform.Cubic.outside n I c)ᶜ)
    (waves : WaveBounds P n q a f R I L c U W (absPrice L (ballLoss H T κ)))
    (core : CoreBounds P n F q a U κ Z H W I)
    (u : I → Bool) (hx : x ∈ innerBall n I H) :
    |evenDensity P n q a f R I κ J c u x -
      Tiles.Inversion.cut n W (RefWave n P F q a I κ u) x| ≤
      exp (-ballLoss H T κ*((I.card:ℝ)*Dsize n p)) +
      invCost Z L W T κ ^ I.card * goalRate n p * gaussEnvelope P I κ u x := by
  have gn := goal_pos (n:=n) (p:=p)
  have ln := localPrice_pos Z L W T
  have en : 0 ≤ gaussEnvelope P I κ u x := exp_nonneg _
  obtain ⟨sp,su,_⟩ := rd.2.2.2.2.2.2 I ne io
  obtain ⟨i,e⟩ := evenDensity_eq kp law rn rd ne io u x
  have cf : Continuous (Function.uncurry (RefWave n P F q a I κ u)) :=
    (gaussianWave_cont ..).add (popWave_cont ..)
  have cm : Measurable (RefWave n P F q a I κ u x) :=
    (cf.comp (continuous_const.prodMk continuous_id)).measurable
  rw [e,Tiles.Inversion.cut]
  refine (compare_covered (A:=ballLoss H T κ)
    (B:=localPrice Z L W T ^ I.card * goalRate n p * gaussEnvelope P I κ u x)
    kp sp sl sub i cm (by positivity) ?_).trans_eq ?_
  · intro v hv
    have h := paired_transfer kp law room waves sp su u hx hv
    have b := inside_error kp law jp loc ne room sq core u hx v
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h b)
  rw [invCost,mul_pow]
  ring

end HD44.Six.Counts.SparseRank.Pop
