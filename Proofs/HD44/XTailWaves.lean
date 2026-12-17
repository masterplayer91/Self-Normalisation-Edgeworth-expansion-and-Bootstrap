import HD44.XTailCompare
import HD44.XTailEvenDensity
import HD44.XTailEvenSum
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


/-- Uniform transform estimates with one absolute allowance both on the
inner comparison and on the annulus. -/
def WaveBounds (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (f : Fin p → Osc.Cubic p)
    (R : ℝ) (I : Finset (Fin p)) (L c U W E : ℝ) :=
  ∀ (s θ : Vec p) (v : I → ℝ), (∀ i, |s i| = 1) → On θ I →
    ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → v ∈ (Uniform.Cubic.outside n I c)ᶜ →
    let t := Osc.Retain.transform P (polynomials P n q a) (baseLevel P n q a)
      (Osc.Retain.region n f R) s θ I v
    let m := finiteWave P n (signDir s θ) (signDir s (extendI I v))
      (faceCoef P n q a θ (extendI I v)) (MarkLF.cutoff U I n)
    ‖t-m‖ ≤ exp (-E*((I.card:ℝ)*Dsize n p)) ∧
    (v ∉ innerBall n I W → ‖t‖ ≤ exp (-E*((I.card:ℝ)*Dsize n p)))

def absPrice (L A : ℝ) := A + (2*√Real.pi+2) + L

def partialTerm (P : RowLaw p) (n : ℕ) [NeZero n] (q a U : ℝ) (I : Finset (Fin p))
    (s θ : Vec p) (x : I → ℝ) (σ : ℝ) (v : I → ℝ) :=
  prefactor I θ (extendI I x) σ v *
    finiteWave P n (signDir s θ) (signDir s (extendI I v))
      (faceCoef P n q a θ (extendI I v)) (MarkLF.cutoff U I n)

theorem partial_transfer (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (room : spatialScale κ H ≤ L) (waves : WaveBounds P n q a f R I L c U W (absPrice L A))
    (sp : 0 < scaleB n p I.card J q) (su : scaleB n p I.card J q ≤ 1)
    (u : I → Bool) (hx : x ∈ innerBall n I H) (hv : v ∈ (Uniform.Cubic.outside n I c)ᶜ) :
    ‖obsInverse P n q a f R I κ J u x v -
      (innerBall n I W).indicator
        (partialTerm P n q a U I (selectSigns I u) (canonicalTilt P I (selectSigns I u) κ x)
          x (scaleB n p I.card J q)) v‖ ≤
        gauLoss n I (scaleB n p I.card J q) A v := by
  obtain ⟨ht,tp,tx⟩ := tilt_admissible kp law room u hx
  obtain ⟨m,e⟩ := waves _ _ v (select_abs I u) ht tp hv
  have pre := Uniform.Cubic.pre_norm sp su tx tp v
  unfold obsInverse Osc.Retain.inversion
  have bd := fun (z : ℂ) (hz : ‖z‖ ≤ exp (-absPrice L A*((I.card:ℝ)*Dsize n p))) =>
    mul_le_mul pre hz (norm_nonneg _) (exp_nonneg _)
  refine le_trans ?_ (show exp (L*((I.card:ℝ)*Dsize n p) -
      (scaleB n p I.card J q)^2*len I v^2/2) *
      exp (-absPrice L A*((I.card:ℝ)*Dsize n p)) ≤ _ from ?_)
  · by_cases hi : v ∈ innerBall n I W
    · rw [Set.indicator_of_mem hi,partialTerm,←mul_sub,norm_mul]
      exact bd _ m
    rw [Set.indicator_of_not_mem hi,sub_zero,norm_mul]
    exact bd _ (e hi)
  rw [gauLoss,absPrice,gau,←exp_add,←exp_add,exp_le_exp]
  linarith only [mul_nonneg (sq_nonneg (scaleB n p I.card J q)) (sq_nonneg (len I v))]

theorem half_error {a b c d : ℂ} (m : ‖a-c‖ ≤ A) (n : ‖b-d‖ ≤ A) :
    ‖(a+b)/2-(c+d)/2‖ ≤ A := by
  rw [←sub_div,show a+b-(c+d) = (a-c)+(b-d) by ring,norm_div,Complex.norm_ofNat]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((norm_add_le ..).trans
    ((add_le_add m n).trans_eq (by ring)))

theorem paired_transfer (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (room : spatialScale κ H ≤ L) (waves : WaveBounds P n q a f R I L c U W (absPrice L A))
    (sp : 0 < scaleB n p I.card J q) (su : scaleB n p I.card J q ≤ 1)
    (u : I → Bool) (hx : x ∈ innerBall n I H) (hv : v ∈ (Uniform.Cubic.outside n I c)ᶜ) :
    let θ := canonicalTilt P I (selectSigns I u) κ x
    let σ := scaleB n p I.card J q
    ‖evenInverse P n q a f R I κ J u x v -
      (innerBall n I W).indicator (fun w =>
        Complex.exp (Tiles.prePhase I θ σ w) * pairedWave P n q a U I κ u x w) v‖ ≤
      gauLoss n I σ A v := by
  have m := partial_transfer kp law room waves sp su u hx hv
  have m' := partial_transfer kp law room waves sp su (swap u) hx hv
  have e := half_error m m'
  dsimp only
  unfold evenInverse
  refine le_trans (le_of_eq ?_) e
  congr 2
  by_cases hi : v ∈ innerBall n I W
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi,Set.indicator_of_mem hi]
    have ht := (tilt_admissible kp law room u hx).1
    have hd : On (extendI I v) I := by intro j hj; simp [extendI,hj]
    let θ := canonicalTilt P I (selectSigns I u) κ x
    let σ := scaleB n p I.card J q
    have pe : Complex.exp (Tiles.prePhase I θ σ v) * prefactor I θ (extendI I x) 0 v =
        prefactor I θ (extendI I x) σ v := by
      have z := Tiles.prefactor_shift I θ (extendI I x) σ v
      rw [sub_mul,one_mul] at z
      exact sub_left_injective z.symm
    unfold partialTerm pairedWave
    dsimp only
    rw [swap_tilt,swap_dir u ht,swap_dir u hd,←mul_assoc,pe]
    ring
  rw [Set.indicator_of_not_mem hi,Set.indicator_of_not_mem hi,Set.indicator_of_not_mem hi,
    zero_add,zero_div]

end HD44.Six.Counts.SparseRank.Pop
