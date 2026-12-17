
-- OrdinaryWildThreeHalves.lean, lines 1 to 119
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

-- OrdinaryWildThreeHalves.lean, lines 647 to 659
open MeasureTheory Set Finset Real Filter
open scoped BigOperators ENNReal
noncomputable section
namespace OrdinaryWildThreeHalves

abbrev Vec (p : ℕ) := Fin p → ℝ
abbrev Rows (n p : ℕ) := Fin n → Vec p

def sample {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) (n : ℕ) :
    Measure (Fin n → α) := Measure.pi fun _ : Fin n => (P : Measure α)

instance {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) (n : ℕ) :
    IsProbabilityMeasure (sample P n) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

-- OrdinaryWildThreeHalves.lean, lines 679 to 692
def logSize (n p : ℕ) : ℝ := 1 + log n + log p
def rate (n p : ℕ) : ℝ := (logSize n p) ^ (3/2 : ℝ) / √(n : ℝ)

def dataClass {p} (P : ProbabilityMeasure (Vec p)) (M κ K : ℝ) : Prop :=
  (∀ j, (∫ x, x j ∂(P : Measure (Vec p))) = 0 ∧
    (∫ x, (x j)^2 ∂(P : Measure (Vec p))) = 1 ∧
    Integrable (fun x : Vec p => (x j)^4) (P : Measure (Vec p)) ∧
    (∫ x, (x j)^4 ∂(P : Measure (Vec p))) ≤ M) ∧
  (∀ z : Vec p, let V := ∫ x, (∑ j, z j * x j)^2 ∂(P : Measure (Vec p))
                κ * (∑ j, (z j)^2) ≤ V ∧ V ≤ K * (∑ j, (z j)^2))

def weightClass (ν : ProbabilityMeasure ℝ) (B : ℝ) : Prop :=
  (∫ w, w ∂(ν : Measure ℝ)) = 0 ∧ (∫ w, w^2 ∂(ν : Measure ℝ)) = 1 ∧
  ∀ᵐ w ∂(ν : Measure ℝ), |w| ≤ B

-- OrdinaryWildThreeHalves.lean, lines 1031 to 1032
def partialSN {ι : Type*} (I : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ I, x i) / √(∑ i ∈ I, (x i)^2)

-- OrdinaryWildThreeHalves.lean, lines 1142 to 1145
theorem logSize_ge_one (n p : ℕ) [NeZero n] [NeZero p] : 1 ≤ logSize n p := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  unfold logSize; linarith [Real.log_nonneg hn,Real.log_nonneg hp]

-- OrdinaryWildThreeHalves.lean, lines 1619 to 1625
theorem rate_squared {n p : ℕ} [NeZero n] [NeZero p] :
    (rate n p)^2 = (logSize n p)^3/(n:ℝ) := by
  have nn := le_trans zero_le_one (logSize_ge_one n p)
  unfold rate; rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
  congr 1
  rw [←Real.rpow_mul_natCast nn, show (3/2:ℝ)*(↑(2:ℕ):ℝ)=(3:ℝ) by norm_num]
  exact Real.rpow_natCast _ 3

-- OrdinaryWildThreeHalves.lean, lines 2405 to 2405
def phase (t:ℝ):ℂ:=Complex.exp ((t:ℂ)*Complex.I)

-- OrdinaryWildThreeHalves.lean, lines 2881 to 2894
def cut (t x : ℝ) : ℝ := if |x|≤t then x else 0

theorem cut_measurable (t : ℝ) : Measurable (cut t) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_id measurable_const

@[simp] theorem abs_cut_le (t x : ℝ) : |cut t x|≤|x| := by
  unfold cut; split_ifs <;> simp [abs_nonneg]

theorem abs_cut_cap {t : ℝ} (ht:0≤t) (x:ℝ) : |cut t x|≤t := by
  unfold cut; split_ifs with h <;> simp_all

theorem int_bdd {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    {f:α→ℝ} (fm:Measurable f) {V:ℝ} (fb:∀x,|f x|≤V) : Integrable f μ :=
  (integrable_const V).mono' fm.aestronglyMeasurable (ae_of_all _ fb)

-- OrdinaryWildThreeHalves.lean, lines 3203 to 3204
def blockAverage {α:Type*} {n:ℕ} (I:Finset (Fin n)) (f:α→ℝ) (x:Fin n→α):ℝ :=
  (∑i∈I,f (x i))/(n:ℝ)

-- OrdinaryWildThreeHalves.lean, lines 12210 to 12219
theorem sample_row_preserving {α:Type*} [MeasurableSpace α] (Q:ProbabilityMeasure α) {n:ℕ} (i:Fin n):
    MeasurePreserving (fun x:Fin n→α=>x i) (sample Q n) (Q:Measure α):=by
  classical
  refine ⟨measurable_pi_apply _,?_⟩
  ext S hS;rw [Measure.map_apply (measurable_pi_apply _) hS]
  change (Measure.pi fun _:Fin n=>(Q:Measure α)) ((Function.eval i) ⁻¹' S)=_
  rw [←univ_pi_update_univ,Measure.pi_pi]
  have id(j:Fin n):(Q:Measure α) (Function.update (fun _:Fin n=>Set.univ) i S j)=
      if j=i then (Q:Measure α) S else 1:=by by_cases h:j=i <;> simp [Function.update,h]
  simp only [id,Finset.prod_ite_eq',Finset.mem_univ,if_true]

-- OrdinaryWildThreeHalves.lean, lines 14946 to 14949
def BoundedDesignMills (ν:ProbabilityMeasure ℝ) (δ C:ℝ):Prop:=
  ∀(n:ℕ)(d:Vec n)(s:ℝ),0<s→(∑i,d i^2)=1→(∀i,(1+s)*|d i|≤δ)→
  (sample ν n).real {w|s^2≤(partialSN univ (fun i=>w i*d i))^2} ≤
    C*exp (-(s^2)/2)/(1+s)*exp (C*(1+s)^3*(∑i,|d i|^3))
end OrdinaryWildThreeHalves
end
