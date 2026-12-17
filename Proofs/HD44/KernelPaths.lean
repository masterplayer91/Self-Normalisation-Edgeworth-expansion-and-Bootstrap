import HD44.KernelEstimate
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {σ h : ℝ}
open Correction

open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S : ℝ}
structure TrialKernel (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (F : Mat p)
    (ω : Weights p C) (q a t A M S T κ s : ℝ) where
  G : Fin p → Vec n → ℝ
  measurable : ∀ j, Measurable (G j)
  paths : TrialSmooth Y ω q t M S G
  integral : KernelEstimate (sample ν n) (fitLinear Y)
    (moved Y q (trialCost S M) (budget n 0 ω Y) s G) n F q A T κ
    (budget n 0 ω Y) (columnCost Y) (fittedApprox ν Y q a t)


theorem trial_kernel (g : Nonempty (TrialKernel ν Y F ω q a t A M S T κ s)) :
    Nonempty (TrialIntegral ν Y F ω q a t A M S T κ s) := by
  obtain ⟨g⟩ := g
  refine ⟨⟨g.G,g.measurable,g.paths,integral_of_kernel (fit_meas _) ?_ (fit_abs _) g.integral⟩⟩
  intro j
  exact (g.measurable j).add measurable_const

def DesignKernels (P : RowLaw p) (n : ℕ) (F : Mat p) (ω : Weights p C)
    (q a M K T κ A S J L δ : ℝ) :=
  ∀ Y : Rows n p, good P M 1 δ ω Y →
    let V := budget n 0 ω Y
    JetBound n F q A V (columnCost Y) (fitJet Y q a 1) ∧
    ∀ ν, ν = W₁ ∨ ν = W₂ →
      let c := coeffAt ν (jetH q a) (jetG q a) Y
      let d := HD44.Six.scale J 1*V
      let z := fee M K T κ * goalRate n p
      JetBound n F q A V (columnCost Y) (fitJet Y q a (Wild45.raw ν 4)) ∧
      Nonempty (TrialKernel ν Y F ω q a (a-c-L*V+d+z) A M S T κ 1) ∧
      Nonempty (TrialKernel ν Y F ω q a (a-c+L*V-d-z) A M S T κ (-1))

theorem design_kernels (d : DesignKernels P n F ω q a M K T κ A S J L δ) :
    DesignIntegrals P n F ω q a M K T κ A S J L δ := by
  intro Y good
  have b := d Y good
  refine ⟨b.1,?_⟩
  intro ν hv
  obtain ⟨jet,left,right⟩ := b.2 ν hv
  exact ⟨jet,trial_kernel left,trial_kernel right⟩

structure PopulationKernel (P : RowLaw p) (n : ℕ) (F : Mat p) (ω : Weights p C)
    (q a M T κ δ B Z H : ℝ) where
  U : Correction.Faces n p
  empirical : Osc.Cubic.Empirical P Z U
  coefficient : JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q a)
  paths : ∀ Y : Rows n p, good P M 1 δ ω Y → ∀ j : Fin p,
    ∃ W : Majorant ω j H, Nonempty (ObservedPath P Y q a (U j Y) W)
  integral : KernelEstimate (sample P n) (popLinear n p) U n F q B T κ
    (goalRate n p) (fun _ => 0) (popApprox P n F q a)


theorem slot_entry_meas (P : RowLaw p) (l : Option (Slot p)) :
    Measurable (fun x : Rows n p => Osc.Cubic.entry P x l) := by
  have tm := Winner.trim_meas (n:=n) (p:=p)
  cases l with
  | none => exact measurable_const
  | some j =>
    cases j <;> simp only [Osc.Cubic.entry,Slot.increment,v2,v3,v4,gram,Correction.z] <;> fun_prop

theorem empirical_meas {U : Correction.Faces n p} (e : Osc.Cubic.Empirical P Z U)
    (j : Fin p) : Measurable (U j) := by
  obtain ⟨d,_,eq⟩ := e j
  rw [eq]
  unfold Osc.Cubic.Tensor.eval
  have me := fun l => slot_entry_meas (n:=n) P l
  refine measurable_const.add (Measurable.div_const ?_ _)
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (((me _).mul (me _)).mul (me _))

theorem population_kernel (g : Nonempty (PopulationKernel P n F ω q a M T κ δ B Z H)) :
    Nonempty (PopulationIntegral P n F ω q a M T κ δ B Z H) := by
  obtain ⟨g⟩ := g
  exact ⟨⟨g.U,g.empirical,g.coefficient,g.paths,integral_of_kernel pop_meas
    (empirical_meas g.empirical) pop_abs g.integral⟩⟩
end SparseRank
end Counts
end HD44.Six
