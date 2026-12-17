import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Data.Matrix.Notation
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Probability.Variance
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Regular
/-! Exact definitions used in Section 4. Reproduced from O41Basic,
Section833TiltBase, Section834Rule and Section840Measurable so the lower
bound can be checked without the unrelated high-dimensional estimates. -/
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves
abbrev Vec (p : ℕ) := Fin p → ℝ
namespace Calibration.Base
def sample {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) (n : ℕ) :
    Measure (Fin n → α) := Measure.pi fun _ : Fin n => (P : Measure α)

instance {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) (n : ℕ) :
    IsProbabilityMeasure (sample P n) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

end Calibration.Base
namespace Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

/- Definitions from Self_Normalized_Bootstrap.lean, lines 324–337,
342–347, 361–363, 367–368, 376–401 and 407–408, in a new namespace. -/
abbrev Rows (n p : ℕ) := Fin n → Fin p → ℝ
abbrev RowLaw (p : ℕ) := ProbabilityMeasure (Fin p → ℝ)
abbrev Resampling (n p : ℕ) := Rows n p → Set (Rows n p) → ℝ

inductive Target where
  | upper
  | absolute
  deriving DecidableEq

def columnNorm {n p} (x : Rows n p) (j : Fin p) : ℝ :=
  Real.sqrt (∑ i, (x i j)^2)

def component {n p} (x : Rows n p) (j : Fin p) : ℝ :=
  (∑ i, x i j) / columnNorm x j

def coordScore (s : Target) (t : ℝ) : ℝ :=
  match s with | .upper => t | .absolute => |t|

def maximum {n p} [NeZero p] (s : Target) (x : Rows n p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => coordScore s (component x j))

def centered {n p} (x : Rows n p) : Rows n p :=
  fun i j => x i j - (∑ k, x k j) / (n : ℝ)

def weighted {n p} (x : Rows n p) (w : Fin n → ℝ) : Rows n p :=
  fun i j => w i * x i j
def wild {n p} (ν : ProbabilityMeasure ℝ) : Resampling n p :=
  fun x A => ((Measure.pi (fun _ : Fin n => (ν : Measure ℝ)))
    {w | weighted (centered x) w ∈ A}).toReal

def cutoff {n p} [NeZero p] (K : Resampling n p)
    (s : Target) (x : Rows n p) (b : ℝ) : ℝ :=
  sInf {t | b ≤ K x {y | maximum s y ≤ t}}

def direct {n p} [NeZero p] (K : Resampling n p)
    (s : Target) (x : Rows n p) (a : ℝ) : Prop :=
  maximum s x ≤ cutoff K s x a

def outerCoverage {n p} [NeZero p] (K : Resampling n p)
    (s : Target) (x : Rows n p) (b : ℝ) : ℝ :=
  K x {y | maximum s y ≤ cutoff K s y b}

def calibratedLevel {n p} [NeZero p] (K : Resampling n p)
    (s : Target) (x : Rows n p) (η a : ℝ) : ℝ := by
  classical
  let A := {b ∈ Set.Icc (η/2) (1-η/2) | a ≤ outerCoverage K s x b}
  exact if A.Nonempty then sInf A else 1-η/2

def double {n p} [NeZero p] (K : Resampling n p)
    (s : Target) (x : Rows n p) (η a : ℝ) : Prop :=
  direct K s x (calibratedLevel K s x η a)

def wildSingle {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) := @direct n p _ (wild ν)
def wildDouble {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) := @double n p _ (wild ν)

variable [NeZero p]
def first (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) :=
  wild ν x {y | maximum .upper y ≤ t}

def again (ν : ProbabilityMeasure ℝ) (x : Rows n p) :=
  outerCoverage (wild ν) .upper x

def draw (x : Rows n p) (w : Fin n → ℝ) := weighted (centered x) w

namespace Control
theorem measurable_draw : Measurable (fun y:Rows n p × Vec n=>draw y.1 y.2):=by
  unfold draw weighted centered
  fun_prop

end Control
end Calibration.Endpoints
end OrdinaryWildThreeHalves
