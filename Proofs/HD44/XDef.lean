import HD44.VTarget
import HD44.MarkLFFace
import HD44.XRDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
open Uniform.Cubic (On selectSigns select_abs signDir extendI len pair)
open TrialPoly (Coord Arr entryD innerBall ball_meas)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {n p m k l : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C H G B Z E J : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {X : Rows n p} {s θ d z : Vec p} {x v : I → ℝ}
variable {ι : Type} [Fintype ι]


def arity : Tuple p → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

def slot : (g : Tuple p) → Fin (arity g) → Slot p
  | .inl u => u
  | .inr (.inl u) => u
  | .inr (.inr u) => u

theorem arity_le (g : Tuple p) : arity g ≤ 3 := by
  rcases g with u|u|u <;> simp [arity]

theorem arity_pos (g : Tuple p) : 1 ≤ arity g := by
  rcases g with u|u|u <;> simp [arity]

def place (w : Fin l → Tuple p) (i : Σ j, Fin (arity (w j))) := slot (w i.1) i.2

def faceCoef (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (θ d : Vec p) :=
  MarkLF.faceCoef n (fun j => jets n (movingFace P n q a j)) θ d 1

theorem poly_decomp (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (j : Fin p) (X : Rows n p) :
    polynomials P n q a j X = baseLevel P n q a j +
      (∑ g, jets n (movingFace P n q a j) g * ∏ i, centered P X (slot g i)) / √(Dsize n p) := by
  rw [polynomials,face,tensor_eval,baseLevel]
  congr 2
  apply sum_congr rfl
  intro g _
  congr 1
  rcases g with u|u|u
  · exact one_product P X u
  · exact two_product P X u
  · exact three_product P X u

def rawWave (_P : RowLaw p) (n : ℕ) (θ d : Vec p) (X : Rows n p) :=
  Complex.exp (Uniform.Cubic.pair (∑ j, θ j*popLinear n p j X) (∑ j,d j*popLinear n p j X))

def marked (P : RowLaw p) (n : ℕ) (θ d : Vec p) (j : ι → Slot p) :=
  ∫ X, rawWave P n θ d X * ∏ i,(centered P X (j i):ℂ) ∂sample P n

def polyPower (P : RowLaw p) (n : ℕ) (θ d : Vec p) (a : Tuple p → ℂ) (l : ℕ) :=
  ∑ w : Fin l → Tuple p, (∏ i, a (w i)) * marked P n θ d (place w)

def finiteWave (P : RowLaw p) (n : ℕ) (θ d : Vec p) (a : Tuple p → ℂ) (N : ℕ) :=
  ∑ l ∈ range N, polyPower P n θ d a l / (l.factorial:ℂ)

end HD44.Six.Counts.SparseRank.Pop
