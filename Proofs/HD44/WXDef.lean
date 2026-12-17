import HD44.WXSymbolDef
import HD44.WXAmplitude
import HD44.WXContractDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

variable {W : Weights p C} {b ρ δ α S σ R₀ j₀ L₀ c₀ : ℝ} {F : Mat p}
variable {ν : ProbabilityMeasure ℝ}

open Uniform.Cubic (extendI len pre_meas prefactor posWeight posWeight_meas inversion
  signedTransform signed_exchange signedLow blockTransform outside outside_meas)
variable {g : ℝ} {x : Vec p} {v : I → ℝ}


open Uniform.Cubic (lowDensity density_identity)
variable {R J U τ : ℝ}
open Uniform.Cubic (selectSigns select_abs)

open Uniform.Cubic (scaleB)
variable {V X Z sign r' : ℝ}


def quadMark (Y : Rows n p) (j : Coord p) (i : Fin n) : ℂ :=
  ((mu n p^2 * (trim Y i j.1 * trim Y i j.2) : ℝ):ℂ)

def markList (Y : Rows n p) (j : ι → Coord p) :=
  List.ofFn fun i => quadMark Y (j ((Fintype.equivFin ι).symm i))

def mixedAt (Y : Rows n p) (j : ι → Coord p) (f : (Fin n → ℂ) → ℂ) :=
  ((markList Y j).foldr symbolD f) 0

def modelWord (Y : Rows n p) (ν : ProbabilityMeasure ℝ) (a : Fin n → ℂ) (l : ℕ)
    (f : Fin l → TrialPoly.Term p) :=
  mixedAt Y (MarkLF.place faceLabels f) (fittedCumulant (Wild45.raw ν 4) a)

def modelWave (Y : Rows n p) (q t : ℝ) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p))
    (κ : ℝ) (u : I → Bool) (x v : I → ℝ) :=
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ x
  prefactor I θ (extendI I x) 0 v *
    contracted Y q t θ I v (modelWord Y ν (amp Y I s θ v))

def generating (ν : ProbabilityMeasure ℝ) (a b : Fin n → ℂ) :=
  ∫ w, Complex.cosh (∑ i,a i * (w i:ℂ)) *
    Complex.exp (∑ i,b i*((w i:ℂ)^2-1)) ∂sample ν n

theorem quadMark_eq (Y : Rows n p) (j : Coord p) (w : Vec n) :
    (∑ i, quadMark Y j i*((w i:ℂ)^2-1)) =
      (noiseSlot Y w j.1 j.2 : ℂ) := by
  rw [noiseSlot,gram,gram,←sum_sub_distrib,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  unfold quadMark weighted
  push_cast
  ring

end HD44.Six.Counts.SparseRank.Tiles
