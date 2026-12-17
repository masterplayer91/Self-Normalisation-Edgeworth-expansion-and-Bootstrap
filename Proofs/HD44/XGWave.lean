import HD44.XGSign
import HD44.XGSlack
import HD44.WZTransferNodes
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

open Tiles (c4 c33 stencil4 stencil33)
theorem canonicalTilt_control (P : RowLaw p) (I : Finset (Fin p)) (s : Vec p) (κ : ℝ) (x : I → ℝ) :
    On (canonicalTilt P I s κ x) I ∧
    ∑ j,(canonicalTilt P I s κ x j)^2 ≤ (2/κ)^2 * ∑ j : I,x j^2 := by
  unfold canonicalTilt
  split_ifs with h
  · exact ⟨(h.choose_spec x).1,(h.choose_spec x).2.2⟩
  simp only [ContinuousLinearMap.zero_apply,Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero]
  exact ⟨fun _ _ => rfl,by positivity⟩
def probeArg (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i l : Vec p)
    (h k : ℝ) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) :=
  let s := selectSigns I u
  let θ := canonicalTilt P I s κ y.1
  (h:ℂ)*amp I s θ y.2 i + (k:ℂ)*amp I s θ y.2 l +
    chartExp n F q t I θ y.2 (h^2 • shiftArr n i + k^2 • shiftArr n l)

def probeScalar4 (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Vec p) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) : ℂ :=
  let s := selectSigns I u
  let θ := canonicalTilt P I s κ y.1
  let a := amp I s θ y.2
  let P := shiftP n F q t I θ y.2
  let Q := shiftQ n F q t I θ y.2
  c4 (a i) (P i) (Q i i)

def wave4 (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Vec p) (u : I → Bool) (x v : I → ℝ) :=
  gaussianWave P I κ u x v * probeScalar4 n P F q t I κ i u (x,v)

theorem wave4_scalar (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Vec p) (u : I → Bool) (x v : I → ℝ) :
    wave4 n P F q t I κ i u x v =
      gaussianWave P I κ u x v * probeScalar4 n P F q t I κ i u (x,v) := rfl

def probeScalar33 (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Vec p) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) : ℂ :=
  let s := selectSigns I u
  let θ := canonicalTilt P I s κ y.1
  let a := amp I s θ y.2
  let P := shiftP n F q t I θ y.2
  let Q := shiftQ n F q t I θ y.2
  c33 (a i) (a l) (P i) (P l) (Q i l + Q l i)

def wave33 (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Vec p) (u : I → Bool) (x v : I → ℝ) :=
  gaussianWave P I κ u x v * probeScalar33 n P F q t I κ i l u (x,v)

theorem wave33_scalar (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Vec p) (u : I → Bool) (x v : I → ℝ) :
    wave33 n P F q t I κ i l u x v =
      gaussianWave P I κ u x v * probeScalar33 n P F q t I κ i l u (x,v) := rfl

def quot4 (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i : Vec p) (h : ℝ)
    (u : I → Bool) (x v : I → ℝ) :=
  stencil4 (fun s => probeWave n P F q t I κ i i s 0 u x v) h

def quot33 (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i l : Vec p) (h : ℝ)
    (u : I → Bool) (x v : I → ℝ) :=
  stencil33 (fun s w => probeWave n P F q t I κ i l s w u x v) h


end HD44.Six.Counts.SparseRank.Pop
