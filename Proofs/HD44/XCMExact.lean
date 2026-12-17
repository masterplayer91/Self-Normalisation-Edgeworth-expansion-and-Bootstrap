import HD44.XCMSigma
import HD44.XCMExpand
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}

open Uniform.Cubic (On extendI selectSigns signDir)
open TrialPoly (entryD basisVec covar)
open Tiles (c4 c33 c22)
open MarkLF (Bdd)
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} {s θ : Vec p} {v : I → ℝ}

theorem scalar_sigma (n : ℕ) [NeZero n] (fac : Factor P F) (q a : ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) (x v : I → ℝ) :
    let s := selectSigns I u
    let θ := canonicalTilt P I s κ x
    let g := baseOne n F q a θ (extendI I v)
    let h := baseTwo n F q a θ (extendI I v)
    let σ := rowSigma P n
    1/(n:ℂ) * probeScalar22Sigma n P F q a I κ u (x,v) =
      (n:ℂ)*((quadSigma P n (numCoeff n I s θ v) + contract1 g σ)^2/2 + contract2 h σ σ) := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have ht := (canonicalTilt_control P I (selectSigns I u) κ x).1
  simp only [probeScalar22Sigma,sigma_quad n fac ht,sigma_first n fac,sigma_second n fac]
  field_simp
  ring

theorem baseModel_exact (n : ℕ) [NeZero n] (fac : Factor P F) (q a : ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) (x v : I → ℝ) :
    let s := selectSigns I u
    let θ := canonicalTilt P I s κ x
    baseModel P n F q a θ (extendI I v) (numArg n (signDir s θ) (signDir s (extendI I v))) =
      1 + probeScalar n P F q a I κ u (x,v) := by
  have ht := (canonicalTilt_control P I (selectSigns I u) κ x).1
  simp only [model_expand,probeScalar,scalar_sigma n fac,probeScalar4,probeScalar33,amp_pop n ht,
    shiftP_decomp,shiftQ_decomp,shift_pop]
  rfl

end HD44.Six.Counts.SparseRank.Pop
