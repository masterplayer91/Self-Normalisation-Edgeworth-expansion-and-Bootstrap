import HD44.WParitySign
import HD44.WInner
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


theorem evenInnerDensity_eq (Y : Rows n p) (q t : ℝ) (s θ : Vec p)
    (x : I → ℝ) (hv : ν = W₁ ∨ ν = W₂) (σ c₀ H : ℝ) :
    evenInnerDensity Y q t s θ (extendI I x) ν I σ c₀ H =
      (innerDensity Y q t s θ (extendI I x) ν I σ c₀ H +
       innerDensity Y q t (-s) θ (extendI I x) ν I σ c₀ H)/2 :=
  Parity.even_density_pair (tileWave_integrable Y q t s θ x hv σ c₀ H)
    (tileWave_integrable Y q t (-s) θ x hv σ c₀ H)

theorem evenInnerDensity_reflect (Y : Rows n p) (q t : ℝ) (s θ : Vec p)
    (x : I → ℝ) (hv : ν = W₁ ∨ ν = W₂) (σ c₀ H : ℝ) :
    evenInnerDensity Y q t s θ (extendI I x) ν I σ c₀ H =
      (innerDensity Y q t s θ (extendI I x) ν I σ c₀ H +
       innerDensity Y q t s θ (extendI I x) (reflectLaw ν) I σ c₀ H)/2 := by
  rw [evenInnerDensity_eq Y q t s θ x hv,innerDensity_reflect]

theorem canonical_even (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (hv : ν = W₁ ∨ ν = W₂) (q t σ c₀ H : ℝ) (u : I → Bool) (x : I → ℝ) :
    (evenInnerDensity Y q t (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
      (extendI I x) ν I σ c₀ H).re =
    ((innerDensity Y q t (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
      (extendI I x) ν I σ c₀ H).re +
    (innerDensity Y q t (selectSigns I (Parity.flip u))
      (canonicalTilt Y I (selectSigns I (Parity.flip u)) κ x)
      (extendI I x) ν I σ c₀ H).re)/2 := by
  rw [evenInnerDensity_reflect Y q t _ _ x hv,canonical_reflect mn kp law r cl io,
    Parity.real_half]

theorem innerDensity_re_int (Y : Rows n p) (I : Finset (Fin p)) (κ : ℝ)
    (hv : ν = W₁ ∨ ν = W₂) (q t σ c₀ H R : ℝ) (a : Vec p) (u : I → Bool) :
    IntegrableOn (fun x => (innerDensity Y q t (selectSigns I u)
      (canonicalTilt Y I (selectSigns I u) κ x) (extendI I x) ν I σ c₀ H).re)
      (Uniform.Cubic.orthant I a ∩ innerBall n I R) := by
  have i := innerDensity_integrable Y q t (selectSigns I u)
    (canonicalTilt Y I (selectSigns I u) κ).continuous hv σ c₀ H R
  exact (i.mono_set (Set.inter_subset_right (s:=Uniform.Cubic.orthant I a))).re

theorem evenInnerDensity_re_int (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (hv : ν = W₁ ∨ ν = W₂) (q t σ c₀ H R : ℝ) (a : Vec p) (u : I → Bool) :
    IntegrableOn (fun x => (evenInnerDensity Y q t (selectSigns I u)
      (canonicalTilt Y I (selectSigns I u) κ x) (extendI I x) ν I σ c₀ H).re)
      (Uniform.Cubic.orthant I a ∩ innerBall n I R) :=
  Parity.pair_integrable (innerDensity_re_int Y I κ hv q t σ c₀ H R a)
    (canonical_even mn kp law r cl io hv q t σ c₀ H) u

/-- Pair the opposite signs at the same spatial point. The canonical
tilt, Gaussian prefactor and domain all agree for the paired integrals. -/
theorem sum_evenInnerDensity (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (hv : ν = W₁ ∨ ν = W₂) (q t σ c₀ H R : ℝ) (a : Vec p) :
    (∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I a ∩ innerBall n I R, (innerDensity Y q t
      (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
      (extendI I x) ν I σ c₀ H).re) =
    ∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I a ∩ innerBall n I R, (evenInnerDensity Y q t
      (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
      (extendI I x) ν I σ c₀ H).re :=
  Parity.sum_pair (innerDensity_re_int Y I κ hv q t σ c₀ H R a)
    (canonical_even mn kp law r cl io hv q t σ c₀ H)

theorem sum_odd_zero (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (hv : ν = W₁ ∨ ν = W₂) (q t σ c₀ H R : ℝ) (a : Vec p) :
    (∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I a ∩ innerBall n I R,
      (innerDensity Y q t (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
        (extendI I x) ν I σ c₀ H).re -
      (evenInnerDensity Y q t (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
        (extendI I x) ν I σ c₀ H).re) = 0 := by
  simp_rw [fun u => integral_sub (innerDensity_re_int Y I κ hv q t σ c₀ H R a u)
    (evenInnerDensity_re_int mn kp law r cl io hv q t σ c₀ H R a u)]
  rw [sum_sub_distrib,sum_evenInnerDensity mn kp law r cl io hv,sub_self]

end HD44.Six.Counts.SparseRank.Tiles
