import HD44.WInnerTilt
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

open Uniform.Cubic (selectSigns select_abs signB orthant outside)
variable {d : Vec p}


/-- Only the Fourier sign is changed. Both terms use the same signed
saddle point, the same spatial argument, and the same displacement. -/
def evenRadialTaylor (Y : Rows n p) (q t : ℝ) (s θ : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (v : I → ℝ) :=
  (radialTaylor Y q t s θ ν I v + radialTaylor Y q t (-s) θ ν I v) / 2

def evenInnerDensity (Y : Rows n p) (q t : ℝ) (s θ x : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (σ c₀ H : ℝ) :=
  (∫ v in (Uniform.Cubic.outside n I c₀)ᶜ ∩ innerBall n I H,
      prefactor I θ x σ v * evenRadialTaylor Y q t s θ ν I v) /
    ((2*Real.pi:ℝ):ℂ)^I.card

namespace Parity

def flip (u : I → Bool) : I → Bool := fun i => !(u i)

theorem flip_inv : Function.Involutive (flip (I:=I)) := by
  intro u
  funext i
  simp [flip]

theorem flip_sign (u : I → Bool) (i : Fin p) (hi : i ∈ I) :
    selectSigns I (flip u) i = -selectSigns I u i := by
  simp only [selectSigns,hi,dif_pos,flip]
  cases u ⟨i,hi⟩ <;> simp [signB]

theorem flip_direction (u : I → Bool) (hd : On d I) :
    signDir (selectSigns I (flip u)) d = signDir (-selectSigns I u) d := by
  funext i
  by_cases hi : i ∈ I
  · simp only [signDir,flip_sign u i hi,Pi.neg_apply]
  · simp [signDir,hd i hi]

theorem flip_through (u : I → Bool) (ht : On θ I)
    (th : Through Y I (selectSigns I u) θ (extendI I x)) :
    Through Y I (selectSigns I (flip u)) θ (extendI I x) := by
  intro i hi
  rw [←th i hi]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ I
  · rw [flip_sign u i hi,flip_sign u j hj]
    ring
  · simp [ht j hj]

theorem flip_tilt (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) (x : I → ℝ) :
    canonicalTilt Y I (selectSigns I (flip u)) κ x = canonicalTilt Y I (selectSigns I u) κ x := by
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec mn kp law r cl io (fun i _ => select_abs I u i) x
  exact (canonicalTilt_unique mn kp law r cl io (fun i _ => select_abs I (flip u) i)
    ht (flip_through u ht th)).symm

theorem flip_radial (u : I → Bool) (ht : On θ I) (v : I → ℝ) :
    radialTaylor Y q t (selectSigns I (flip u)) θ ν I v =
      radialTaylor Y q t (-selectSigns I u) θ ν I v := by
  have hd : On (fun j => extendI I v j / len I v) I := by
    intro i hi; simp [extendI,hi]
  unfold radialTaylor trialTaylor
  rw [flip_direction u ht,flip_direction u hd]

end Parity

end HD44.Six.Counts.SparseRank.Tiles
