import HD44.WParityBase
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


/-- The one-coordinate multiplier law reflected through the origin. -/
def reflectLaw (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ν.map (f:=fun x => -x) measurable_neg.aemeasurable

namespace Parity

theorem sample_reflect (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    sample (reflectLaw ν) n = Measure.map (fun w : Vec n => -w) (sample ν n) := by
  apply Measure.pi_eq
  intro A hA
  rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hA)]
  have e : (fun w : Vec n => -w) ⁻¹' (Set.univ.pi A) =
      Set.univ.pi (fun i => (fun x : ℝ => -x) ⁻¹' (A i)) := rfl
  rw [e]
  change (Measure.pi (fun _ : Fin n => (ν:Measure ℝ))) _ = _
  rw [Measure.pi_pi]
  apply prod_congr rfl;intro i _
  exact (Measure.map_apply measurable_neg (hA i)).symm

theorem fit_neg (Y : Rows n p) (w : Vec n) (j : Fin p) :
    fitLinear Y j (-w) = -fitLinear Y j w := by
  simp [fitLinear,weighted,sum_neg_distrib,neg_div]

theorem noise_neg (Y : Rows n p) (w : Vec n) (j k : Fin p) :
    noiseSlot Y (-w) j k = noiseSlot Y w j k := by
  simp [noiseSlot,gram,weighted]

theorem noise_reflect (Y : Rows n p) (θ d : Vec p) (y : ℝ) (ν : ProbabilityMeasure ℝ)
    (j : ι → Fin p × Fin p) :
    (∫ w,MarkLF.noiseBlock Y (-θ) (-d) y j w ∂sample ν n) =
      ∫ w,MarkLF.noiseBlock Y θ d y j w ∂sample (reflectLaw ν) n := by
  have me : MeasurableEmbedding (fun w : Vec n => -w) :=
    (MeasurableEquiv.neg (Vec n)).measurableEmbedding
  rw [sample_reflect,me.integral_map]
  apply integral_congr_ae
  filter_upwards with w
  simp [MarkLF.noiseBlock,fit_neg,noise_neg]

theorem taylor_reflect {m : ι → ℕ} (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (ν : ProbabilityMeasure ℝ) (z : ι → ℂ) (j : ∀ i,Fin (m i) → Fin p × Fin p) :
    MarkLF.lowerTaylor Y (-θ) (-d) y ν z j =
      MarkLF.lowerTaylor Y θ d y (reflectLaw ν) z j := by
  simp only [MarkLF.lowerTaylor,MarkLF.lowerWord,noise_reflect]

theorem sign_neg (s θ : Vec p) : signDir (-s) θ = -signDir s θ := by
  funext i
  simp [signDir]

end Parity

/-- Flipping all signs is exactly reflection of the multiplier law,
since the random covariance slots are even in the multiplier vector. -/
theorem radial_reflect (Y : Rows n p) (q t : ℝ) (s θ : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (v : I → ℝ) :
    radialTaylor Y q t (-s) θ ν I v = radialTaylor Y q t s θ (reflectLaw ν) I v := by
  unfold radialTaylor trialTaylor
  rw [Parity.sign_neg,Parity.sign_neg,Parity.taylor_reflect]

theorem evenRadial_reflect (Y : Rows n p) (q t : ℝ) (s θ : Vec p)
    (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (v : I → ℝ) :
    evenRadialTaylor Y q t s θ ν I v =
      (radialTaylor Y q t s θ ν I v + radialTaylor Y q t s θ (reflectLaw ν) I v)/2 := by
  rw [evenRadialTaylor,radial_reflect]

end HD44.Six.Counts.SparseRank.Tiles
