import HD44.UUpperCore
import HD44.DensityTarget
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic
open Counts.SparseRank (popLinear kernelBlock blockExponent blurWidth)
open Correction (Faces)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}

def point (Y : Faces n p) (a s : Vec p) (X : Rows n p) (j : Fin p) :=
  s j * popLinear n p j X - (Y j X - a j)
def transform (P : RowLaw p) (Y : Faces n p) (a : Vec p) (D : Set (Rows n p))
    (s θ : Vec p) (I : Finset (Fin p)) (v : I → ℝ) :=
  ∫ X in D, inside I θ (point Y a s X) v ∂sample P n
def inversion (P : RowLaw p) (Y : Faces n p) (a : Vec p) (D : Set (Rows n p))
    (s θ x : Vec p) (I : Finset (Fin p)) (σ : ℝ) (v : I → ℝ) :=
  prefactor I θ x σ v * transform P Y a D s θ I v
def density (P : RowLaw p) (Y : Faces n p) (a : Vec p) (D : Set (Rows n p))
    (s x : Vec p) (I : Finset (Fin p)) (σ : ℝ) :=
  ∫ X in D, ∏ j : I,normalDensity σ (point Y a s X j - x j) ∂sample P n
def lowPart (P : RowLaw p) (Y : Faces n p) (a : Vec p) (D : Set (Rows n p))
    (s θ x : Vec p) (I : Finset (Fin p)) (σ c : ℝ) :=
  (∫ v in (outside n I c)ᶜ,inversion P Y a D s θ x I σ v) / ((2*Real.pi : ℝ):ℂ)^I.card
def signedDensity (P : RowLaw p) (Y : Faces n p) (a : Vec p) (D : Set (Rows n p))
    (I : Finset (Fin p)) (σ : ℝ) (u : I → Bool) (x : I → ℝ) :=
  density P Y a D (selectSigns I u) (extendI I x) I σ
end Osc.Retain
end HD44.Six
