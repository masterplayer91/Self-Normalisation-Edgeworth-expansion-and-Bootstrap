import HD44.WZShiftDef
import HD44.WZChartExpDef
import HD44.WYSymbolPrice
import HD44.WXAmplitude
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p] {Y : Rows n p}
variable {D : Rows m p} {I : Finset (Fin p)} {x : Arr p}
open Uniform.Cubic (selectSigns extendI)
open Winner (freq)
variable {P : RowLaw p} {M κ K b ρ q η T t h k : ℝ}

open Uniform.Cubic (On signDir)
theorem amp_sum (Y : Rows n p) (I : Finset (Fin p)) (s θ : Vec p)
    (ht : On θ I) (v : I → ℝ) (i : Fin n) :
    amp Y I s θ v i =
      ∑ j : I, Uniform.Cubic.pair (θ j) (v j) * ((s j * trim Y i j / √(n:ℝ) : ℝ) : ℂ) := by
  have f : Uniform.Cubic.frequency Y (signDir s θ) 1 i =
      ∑ j : I, (s j * trim Y i j / √(n:ℝ)) * θ j := by
    rw [Uniform.Cubic.frequency,Uniform.Cubic.project,
      Gauss.restrict I _ (fun j hj => by simp [signDir,ht j hj]),mul_sum]
    apply sum_congr rfl
    intro j _
    unfold signDir
    ring
  rw [amp,f,amp_freq]
  simp only [Uniform.Cubic.pair,Complex.ofReal_sum,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

theorem probe_exponent (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p))
    (i l : Fin n) (h k : ℝ) (u : I → Bool) (θ : Vec p) (ht : On θ I) (v : I → ℝ) :
    let s := selectSigns I u
    let m := probeShift Y q t I i l h k u
    Uniform.Cubic.pair (∑ j : I, θ j * m j) (∑ j : I, v j * m j) =
      (h:ℂ)*amp Y I s θ v i + (k:ℂ)*amp Y I s θ v l +
        chartExp Y q t I θ v (h^2 • shiftArr Y i + k^2 • shiftArr Y l) := by
  intro s m
  rw [amp_sum Y I s θ ht,amp_sum Y I s θ ht,chartExp]
  simp only [Uniform.Cubic.pair,Complex.ofReal_sum,sum_mul,mul_sum,
    ←sum_add_distrib,←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  unfold m probeShift s
  push_cast
  ring

theorem probeWave_exp (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Fin n) (h k : ℝ) (u : I → Bool) (x v : I → ℝ) :
    let s := selectSigns I u
    let θ := canonicalTilt Y I s κ x
    probeWave Y q t I κ i l h k u x v =
      gaussianWave Y I κ u x v * Complex.exp
        ((h:ℂ)*amp Y I s θ v i + (k:ℂ)*amp Y I s θ v l +
          chartExp Y q t I θ v (h^2 • shiftArr Y i + k^2 • shiftArr Y l)) := by
  intro s θ
  exact congrArg (fun z => gaussianWave Y I κ u x v * Complex.exp z)
    (probe_exponent Y q t I i l h k u θ (tilt_control Y I s κ x).1 v)

end HD44.Six.Counts.SparseRank.Tiles
