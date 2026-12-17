import HD44.XTailCore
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


theorem reference_cont (n : ℕ) [NeZero n] (P : RowLaw p) (F : Mat p) (q a : ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (RefWave n P F q a I κ u)) :=
  (gaussianWave_cont ..).add (popWave_cont ..)

theorem integral_cut_bound {g : (I → ℝ) → (I → ℝ) → ℂ} (kp : 0 < κ)
    (bn : 0 ≤ B)
    (hb : ∀ v ∈ innerBall n I W, ‖g x v‖ ≤ B * exp (-(κ/4)*len I v^2)) :
    |Tiles.Inversion.cut n W g x| ≤ B * (√(Real.pi/(κ/4)))^I.card := by
  obtain ⟨i,e⟩ := TrialPoly.radial_volume I (by positivity : 0 < κ/4)
  refine (Tiles.Inversion.normalized_re _ _).trans ?_
  refine (norm_integral_le_of_norm_le (i.const_mul B).integrableOn
    ((ae_restrict_iff' (ball_meas ..)).mpr (Eventually.of_forall hb))).trans ?_
  rw [integral_const_mul,←e]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral i (Eventually.of_forall fun _ => exp_nonneg _)) bn

theorem integral_cut_int {g : (I → ℝ) → (I → ℝ) → ℂ}
    (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (u : I → Bool) (cf : Continuous (Function.uncurry g))
    (hb : ∀ x ∈ innerBall n I H,
      |Tiles.Inversion.cut n W g x| ≤ B * gaussEnvelope P I κ u x) :
    IntegrableOn (Tiles.Inversion.cut n W g) (innerBall n I H) := by
  have i := (envelope_integrable kp law fac u).const_mul B
  refine Integrable.mono' i.integrableOn
    (Tiles.Inversion.cut_meas n W cf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (ball_meas n I H)] with x hx
  rw [Real.norm_eq_abs]
  exact hb x hx

def refPrice (Z κ : ℝ) := (1+exp Z) * √(Real.pi/(κ/4))

theorem refPrice_nn (Z κ : ℝ) : 0 ≤ refPrice Z κ := by
  unfold refPrice; positivity

theorem reference_bound (kp : 0 < κ) (law : Laws P M κ K b ρ) (ne : I.Nonempty)
    (rs : goalRate n p ≤ 1) (core : CoreBounds P n F q a U κ Z H W I)
    (u : I → Bool) (x : I → ℝ) (hx : x ∈ innerBall n I H) :
    |Tiles.Inversion.cut n W (RefWave n P F q a I κ u) x| ≤
      refPrice Z κ ^ I.card * gaussEnvelope P I κ u x := by
  have en : 0 ≤ gaussEnvelope P I κ u x := exp_nonneg _
  refine (integral_cut_bound (B:=(1+exp Z)^I.card * gaussEnvelope P I κ u x) kp
    (by positivity) ?_).trans_eq ?_
  · intro v hv
    have b := (core u x v hx hv).2.trans (mul_le_of_le_one_right (exp_nonneg _) (eps_sq_le rs))
    refine (ref_local ne b).trans ((mul_le_mul_of_nonneg_right (wave_norm kp law u x v)
      (by positivity)).trans_eq ?_)
    ring
  rw [refPrice,mul_pow]
  ring

theorem probe_bound (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (core : CoreBounds P n F q a U κ Z H W I)
    (u : I → Bool) (x : I → ℝ) (hx : x ∈ innerBall n I H) :
    |Tiles.Inversion.cut n W (popWave n P F q a I κ u) x| ≤
      ((exp Z * √(Real.pi/(κ/4)))^I.card * eps n p^2) * gaussEnvelope P I κ u x := by
  have en : 0 ≤ gaussEnvelope P I κ u x := exp_nonneg _
  refine (integral_cut_bound (B:=((exp Z)^I.card * eps n p^2) * gaussEnvelope P I κ u x)
    kp (by positivity) ?_).trans_eq ?_
  · intro v hv
    have b := (core u x v hx hv).2
    rw [mul_comm Z,exp_nat_mul] at b
    rw [popWave,norm_mul]
    exact (mul_le_mul (wave_norm kp law u x v) b (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [mul_pow]
  ring

end HD44.Six.Counts.SparseRank.Pop
