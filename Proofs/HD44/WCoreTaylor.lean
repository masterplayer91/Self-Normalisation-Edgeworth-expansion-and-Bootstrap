import HD44.WCoreNoise
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

theorem len_direction (I : Finset (Fin p)) (v : I → ℝ) (i : Fin p) :
    len I v * (extendI I v i / len I v) = extendI I v i := by
  by_cases nz : len I v = 0
  · have h : (len I v)^2 = ∑ j,extendI I v j^2 := Real.sq_sqrt (by positivity)
    have h' : (extendI I v i)^2 ≤ ∑ j,extendI I v j^2 :=
      single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
    rw [← h,nz] at h'
    rw [nz,zero_mul]
    nlinarith
  · exact mul_div_cancel₀ _ nz

theorem radial_coef (n : ℕ) (I : Finset (Fin p)) (v : I → ℝ) (a : Fin p → ι → ℝ) (θ : Vec p) :
    MarkLF.faceCoef n a θ (fun i => extendI I v i / len I v) (len I v) =
      MarkLF.faceCoef n a θ (extendI I v) 1 := by
  funext i
  unfold MarkLF.faceCoef contract
  congr 1
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show -(len I v/√(Dsize n p)) = -(1/√(Dsize n p))*len I v by ring,
    mul_assoc,← mul_assoc (len I v),len_direction]

/-- Absorb the radius in the frequency vector. The resulting expression
is also defined at the zero vector without dividing by the radius. -/
theorem radial_linear (Y : Rows n p) (q t : ℝ) (s θ : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (v : I → ℝ) :
    radialTaylor Y q t s θ ν I v = trialTaylor Y q t s θ (extendI I v) 1 ν := by
  have eq (w : Vec n) :
      len I v * (∑ j, signDir s (fun i => extendI I v i / len I v) j * fitLinear Y j w) =
      1 * (∑ j, signDir s (extendI I v) j * fitLinear Y j w) := by
    rw [one_mul,mul_sum]
    simp only [signDir,←mul_assoc,len_direction]
  unfold radialTaylor trialTaylor
  rw [radial_coef]
  simp only [MarkLF.lowerTaylor,MarkLF.lowerWord,MarkLF.noiseBlock,eq]

/-- The Fourier kernel through total noise degree three. Only the even
part of the linear statistic enters, with unchanged polynomial coefficients. -/
def coreTaylor (Y : Rows n p) (q t : ℝ) (s θ : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (v : I → ℝ) :=
  coreSum Y (signDir s θ) (signDir s (extendI I v)) ν
    (MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1) faceLabels

theorem even_radial_cosh (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p)
    (q t : ℝ) (s θ : Vec p) (I : Finset (Fin p)) (v : I → ℝ) :
    evenRadialTaylor Y q t s θ ν I v = coreTaylor Y q t s θ ν I v := by
  have neg (d : Vec p) : signDir (-s) d = -signDir s d := by
    funext j
    simp only [signDir,Pi.neg_apply,mul_neg]
  rw [evenRadialTaylor,radial_linear,radial_linear,coreTaylor,coreSum_eq hv]
  unfold trialTaylor
  rw [neg,neg]

end HD44.Six.Counts.SparseRank.Tiles
