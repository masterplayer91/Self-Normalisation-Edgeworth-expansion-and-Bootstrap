import HD44.XTailInterface
import HD44.WYTail
import HD44.WPre
import HD44.WCoreMass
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

set_option maxHeartbeats 500000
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


theorem swap_sign (u : I → Bool) (i : Fin p) (hi : i ∈ I) :
    selectSigns I (swap u) i = -selectSigns I u i := by
  simp only [selectSigns,dif_pos hi,swap]
  cases u ⟨i,hi⟩ <;> simp [Uniform.Cubic.signB]

theorem swap_twice (u : I → Bool) : swap (swap u) = u := by
  ext i
  simp [swap]

theorem swap_dir (u : I → Bool) (hs : On s I) :
    signDir (selectSigns I (swap u)) s = signDir (-selectSigns I u) s := by
  ext i
  by_cases hi : i ∈ I
  · simp only [signDir,Pi.neg_apply,swap_sign u i hi]
  simp [signDir,hs i hi]

theorem swap_tilt (P : RowLaw p) (I : Finset (Fin p)) (u : I → Bool) (κ : ℝ) :
    canonicalTilt P I (selectSigns I (swap u)) κ =
    canonicalTilt P I (selectSigns I u) κ := by
  have e (d : Vec p) (hd : On d I) (z : Vec p) :
      Through P I (selectSigns I (swap u)) d z ↔ Through P I (selectSigns I u) d z := by
    have he (i : Fin p) (hi : i ∈ I) (j : Fin p) :
        (selectSigns I (swap u) i * correl P i j * selectSigns I (swap u) j) * d j =
        (selectSigns I u i * correl P i j * selectSigns I u j) * d j := by
      by_cases hj : j ∈ I
      · rw [swap_sign u i hi,swap_sign u j hj]; ring
      simp [hd j hj]
    exact forall_congr' fun i => forall_congr' fun hi => by simp_rw [he i hi]
  have ee (d : Vec p) (z : Vec p) (b : Prop) :
      (On d I ∧ Through P I (selectSigns I (swap u)) d z ∧ b) =
      (On d I ∧ Through P I (selectSigns I u) d z ∧ b) := by
    by_cases hd : On d I
    · simp [e d hd]
    simp [hd]
  let pred := fun s : Vec p => fun m : (I → ℝ) →L[ℝ] Vec p =>
    ∀ x : I → ℝ, On (m x) I ∧ Through P I s (m x) (extendI I x) ∧
      ∑ j, (m x j)^2 ≤ (2/κ)^2 * ∑ j : I, x j^2
  have eq : pred (selectSigns I (swap u)) = pred (selectSigns I u) := by
    funext m
    exact propext (forall_congr' fun x => Iff.of_eq (ee _ _ _))
  let chooseIt := fun h : ((I → ℝ) →L[ℝ] Vec p) → Prop =>
    if a : ∃ m, h m then a.choose else 0
  exact congrArg chooseIt eq

end HD44.Six.Counts.SparseRank.Pop
