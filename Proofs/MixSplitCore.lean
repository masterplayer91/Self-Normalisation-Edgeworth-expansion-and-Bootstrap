import EndpointRetained
import GaussianSplit

/-! Row-level changes for an arbitrary shifted, retained experiment. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

abbrev State (p : ℕ) := Vec p × Vec p
abbrev stdLaw (p : ℕ) : Measure (Vec p) := ShiftedInversion.freq p

def dataStep (n : ℕ) (x : Vec p) : State p :=
  ((stepSize n) • cutVec (√(n:ℝ)) x,
   (stepSize n)^2 • (fun j => (cutVec (√(n:ℝ)) x j)^2))

def gaussStep (n : ℕ) (y : Vec p) : State p :=
  ((stepSize n) • y, (stepSize n)^2 • (fun _ => (1:ℝ)))

theorem mat_meas (A : Matrix (Fin p) (Fin p) ℝ) : Measurable A.mulVec := by
  unfold Matrix.mulVec dotProduct
  fun_prop

def gaussLaw (A : Matrix (Fin p) (Fin p) ℝ) : RowLaw p :=
  ⟨(stdLaw p).map A.mulVec, isProbabilityMeasure_map (mat_meas A).aemeasurable⟩

def delta (P Q : RowLaw p) (n : ℕ) (F : State p → ℝ) (u : State p) :=
  (∫ x, F (u + dataStep n x) ∂(P : Measure (Vec p))) -
  (∫ y, F (u + gaussStep n y) ∂(Q : Measure (Vec p)))

def samplePart (k : ℕ) {n : ℕ} (x : Rows n p) : State p :=
  ∑ j : Fin n, if j.val < k then dataStep n (x j) else 0

def gaussianPart (A : Matrix (Fin p) (Fin p) ℝ) (n m : ℕ) (z : Vec p) : State p :=
  ((stepSize n) • (√(m:ℝ) • A.mulVec z), (stepSize n)^2 • (fun _ => (m:ℝ)))

def accept (d : ℝ → ℝ) (B : Set (Vec p)) (u : State p) :=
  B.indicator (fun _ => (1:ℝ)) (fun j => u.1 j / d (u.2 j))

def residual (d : ℝ → ℝ) (L : ℝ) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (n i k m : ℕ) (u : State p) :=
  ∫ x : Rows n p in (manyBad L i)ᶜ,
    ∫ z, accept d B (u + samplePart k x + gaussianPart A n m z) ∂stdLaw p ∂rawSample P n

end SelfNormalized.FixedEndpoint.Mixed
