import HD44.XGShift
import HD44.XCDef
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

open TrialPoly (Arr Coord)
open Osc.Cubic.Observed (level_gram)
def shiftArr (n : ℕ) (i : Vec p) : Arr p :=
  fun r => Dsize n p * (i r.1 * i r.2)

theorem shiftArr_scatter (n : ℕ) [NeZero n] (F : Mat p) (i l : Vec p) (s w : ℝ) :
    cov n F (s^2 • shiftArr n i + w^2 • shiftArr n l) =
      gram (extendRows (rowsOf F) i l s w) := by
  funext j k
  simp only [cov,shiftArr,extended_gram,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  field_simp
  ring

theorem chart_shift_exact (n : ℕ) [NeZero n] (F : Mat p) (q t : ℝ) (j : Fin p) (i l : Vec p) (s w : ℝ) :
    chart n F q t j (s^2 • shiftArr n i + w^2 • shiftArr n l) =
    let D := extendRows (rowsOf F) i l s w
    cut n D q t * columnNorm D j := by
  dsimp only
  rw [chart,shiftArr_scatter,norm_gram,level_gram,mul_comm]

def probeShift (n : ℕ) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (i l : Vec p)
    (h k : ℝ) (u : I → Bool) (j : I) :=
  selectSigns I u j * (h * i j + k * l j) -
    (chart n F q t j (h^2 • shiftArr n i + k^2 • shiftArr n l) - cut n (rowsOf F) q t)

def probeWave (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Vec p) (h k : ℝ) (u : I → Bool) (x v : I → ℝ) :=
  let θ := canonicalTilt P I (selectSigns I u) κ x
  let m := probeShift n F q t I i l h k u
  gaussianWave P I κ u x v * Complex.exp
    (Uniform.Cubic.pair (∑ j : I, θ j * m j) (∑ j : I, v j * m j))

def amp (I : Finset (Fin p)) (s θ : Vec p) (v : I → ℝ) (i : Vec p) :=
  ∑ j : I, Uniform.Cubic.pair (θ j) (v j) * ((s j * i j : ℝ) : ℂ)

def chartExp (n : ℕ) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (θ : Vec p)
    (v : I → ℝ) (d : TrialPoly.Arr p) : ℂ :=
  -(∑ j : I, Uniform.Cubic.pair (θ j) (v j) *
    ((chart n F q t j d - chart n F q t j 0:ℝ):ℂ))

def shiftP (n : ℕ) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (θ : Vec p)
    (v : I → ℝ) (i : Vec p) : ℂ :=
  -(∑ j, Uniform.Cubic.pair (θ j) (extendI I v j) *
    ((fderiv ℝ (chart n F q t j) 0 (shiftArr n i) : ℝ):ℂ))

def shiftQ (n : ℕ) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (θ : Vec p)
    (v : I → ℝ) (i l : Vec p) : ℂ :=
  -(∑ j, Uniform.Cubic.pair (θ j) (extendI I v j) *
    ((iteratedFDeriv ℝ 2 (chart n F q t j) 0 ![shiftArr n i,shiftArr n l] : ℝ):ℂ)) / 2

end HD44.Six.Counts.SparseRank.Pop
