import HD44.RInterFace
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

variable {y : Spec p} {J : Coord p → ℝ} {nn : ∀ i, 0 ≤ J i}

open Uniform.Cubic (faceWave On signDir contract faceScore extendI len blockTransform Tilts selectSigns select_abs)
open Wild45 (W₁ W₂)
variable {L G g τ : ℝ} {θ s₁ : Vec p} {ν : ProbabilityMeasure ℝ}

theorem trialTaylor_zero (Y : Rows n p) (q t : ℝ) (s θ d e : Vec p)
    (ν : ProbabilityMeasure ℝ) :
    trialTaylor Y q t s θ d 0 ν = trialTaylor Y q t s θ e 0 ν := by
  simp only [trialTaylor,MarkLF.lowerTaylor,MarkLF.lowerWord,MarkLF.noiseBlock,
    MarkLF.faceCoef,contract,zero_div,neg_zero,zero_mul]

theorem trial_radial (ne : I.Nonempty) (Y : Rows n p) (q t : ℝ) (s θ : Vec p)
    (ν : ProbabilityMeasure ℝ) (v : I → ℝ) :
    ∃ d, On d I ∧ ∑ j,d j^2 = 1 ∧
      blockTransform Y (labels p) (coefficients n (chart Y q t)) s θ ν I v =
        faceWave Y (labels p) (coefficients n (chart Y q t)) s θ d (len I v) ν ∧
      radialTaylor Y q t s θ ν I v = trialTaylor Y q t s θ d (len I v) ν := by
  have h : (len I v)^2 = ∑ j,extendI I v j^2 := Real.sq_sqrt (by positivity)
  rcases (show 0 ≤ len I v from sqrt_nonneg _).eq_or_lt with hz | hp
  · obtain ⟨i,hi⟩ := ne
    let d : Vec p := fun j => if j = i then 1 else 0
    have zv : ∀ j, extendI I v j = 0 := by
      intro j
      have b : (extendI I v j)^2 ≤ ∑ u,extendI I v u^2 :=
        single_le_sum (fun u _ => sq_nonneg _) (mem_univ j)
      rw [←h,←hz] at b
      nlinarith
    refine ⟨d,?_,?_,?_,?_⟩
    · intro j hj
      simp [d,show j ≠ i from fun e => hj (e.symm ▸ hi)]
    · simp [d,ite_pow]
    · simp only [blockTransform,faceWave,zv,←hz,zero_mul,sum_const_zero]
    · rw [radialTaylor,←hz,trialTaylor_zero]
  · let d := fun j => extendI I v j / len I v
    refine ⟨d,?_,?_,?_,rfl⟩
    · intro j hj
      simp [d,extendI,hj]
    · simp only [d,div_pow,←Finset.sum_div]
      rw [←h,div_self (by positivity)]
    · unfold blockTransform faceWave
      apply integral_congr_ae
      filter_upwards with w
      rw [Finset.mul_sum]
      simp only [d,←mul_assoc,mul_div_cancel₀ _ hp.ne']

end HD44.Six.Counts.SparseRank.TrialPoly
