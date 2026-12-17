import HD44.LaplaceBudget
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

open Counts.SparseRank (fitLinear)
variable {G c₀ H₁ U : ℝ} {θ s : Vec p} {l : Labels ι p} {a : Fin p → ι → ℝ}

open Counts.SparseRank (blurWidth blockExponent)
variable {σ : ℝ}

open GaussianPair (dens0 density N)
open Counts.SparseRank (kernelBlock tailKernel tailKernel_eq)

variable {d₀ : ℝ} {b t : Vec p}

open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Counts (Mat Sheet massCost table)
open Counts.SparseRank (KernelEstimate)
variable {V : ℝ} {e : Fin p → ℝ} {φ : Sheet p}

def UniformFitReduction (M κ U C T L c₀ d₀ J τ : ℝ) :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
  ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ U → Mill.design P M Y →
  ∀ ν, (ν = W₁ ∨ ν = W₂) → ∀ q, Location n p q T →
  ∀ (ι : Type) [Fintype ι] (l : Labels ι p) (a : Fin p → ι → ℝ),
    (∀ j, ∑ i, |a j i| ≤ C) → ∀ t : Vec p, (∀ j,d₀ ≤ t j) →
  ∀ (F : Mat p) (A V : ℝ) (e : Vec p) (φ : Sheet p),
    LowComparison Y l a t ν F q A T κ V e φ J L c₀ →
    KernelEstimate (sample ν n) (fitLinear Y) (faceThreshold Y l a t) n F q A T κ V e φ

theorem kernel_from_low (mn : 0 ≤ M) (kp : 0 < κ) (cn : 0 < C) (cp : 0 < c₀)
    (ln : 0 ≤ L) (un : 0 ≤ U) (tu : 1 ≤ T) (dp : 0 < d₀) :
    ∃ J : ℝ, 1 ≤ J ∧ ∃ τ : ℝ, 0 < τ ∧ UniformFitReduction M κ U C T L c₀ d₀ J τ := by
  have mp : 0 ≤ margin T κ := by unfold margin;positivity
  obtain ⟨J,jp,τ,tp,hi⟩ := uniform_laplace_block mn kp cn cp ln un mp tu
    (show 0 < d₀/2 by positivity)
  obtain ⟨δ,ds,hδ⟩ := width_small_uniform (show 0 < d₀/4 by positivity) T
  refine ⟨J,jp,min τ δ,lt_min tp ds,?_⟩
  intro n p hn hp rate P Y std law des ν hv q loc ι inst l a ca t base F A V e φ comp I ine io
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp rate
  obtain ⟨sp,_,hh,he,tail,me,rare,est⟩ := hi n p r₁ P Y std law des ν hv I ine io q loc ι l
  obtain ⟨θ₁,θ₂,t₁,t₂,g₁,g₂⟩ := comp I ine io
  refine ⟨chart Y l 51,scaleB n p I.card J q,heightB n p I.card J,me,sp,hh,he,tail,rare,?_,?_⟩
  · have wr : 0 ≤ blurWidth n p I.card q := he ▸ (mul_pos sp hh).le
    have z := est a ca θ₁ t₁ t (2*blurWidth n p I.card q) (fun j _ => by linarith [base j])
    have er := z.trans (exponential_charge (T:=T) (κ:=κ) ine)
    linarith only [g₁, (abs_le.mp er).1]
  · have wr := hδ n p r₂ q loc I.card io
    have z := est a ca θ₂ t₂ t (-(2*blurWidth n p I.card q)) (fun j _ => by linarith [base j])
    have er := z.trans (exponential_charge (T:=T) (κ:=κ) ine)
    linarith only [g₂,(abs_le.mp er).2]

end Cubic
end Uniform
end HD44.Six
