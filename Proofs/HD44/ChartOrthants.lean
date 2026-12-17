import HD44.SignedIntegration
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

def orthant (I : Finset (Fin p)) (t : Vec p) := {x : I → ℝ | ∀ j : I, t j < x j}

theorem orthant_meas (I : Finset (Fin p)) (t : Vec p) :
    MeasurableSet (orthant I t) := by
  unfold orthant
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)

theorem cut_at (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s t : Vec p) (I : Finset (Fin p)) (σ : ℝ) (w : Vec n) (x : I → ℝ) :
    cutProd Y l a s t I σ w x =
      (orthant I t).indicator (fun v =>
        ∏ j : I,normalDensity σ (faceScore Y l a s w j-extendI I v j)) x := by
  by_cases g : x ∈ orthant I t
  · rw [Set.indicator_of_mem g]
    apply prod_congr rfl
    intro j _
    have h : t j < x j := g j
    simp [cutDensity,h,extendI,j.property]
  · rw [Set.indicator_of_not_mem g]
    change ¬∀ j : I,t j < x j at g
    obtain ⟨j,h⟩ := not_forall.mp g
    exact prod_eq_zero (mem_univ j) (by simp [cutDensity,h])

theorem signed_orthant (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s t : Vec p) (I : Finset (Fin p)) (sp : 0 < σ) (ν : ProbabilityMeasure ℝ) :
    (∫ w in chart Y l 51,(∫ x,cutProd Y l a s t I σ w x) ∂sample ν n) =
    ∫ x in orthant I t,smoothDensity Y l a s (extendI I x) ν I σ := by
  rw [integral_integral_swap (cut_joint Y l a s t I sp ν),
    ←integral_indicator (orthant_meas I t)]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [cut_at]
  by_cases g : x ∈ orthant I t
  · simp only [Set.indicator_of_mem g,smoothDensity]
  · simp [g]

def selectSigns (I : Finset (Fin p)) (u : I → Bool) : Vec p :=
  fun j => if h : j ∈ I then signB (u ⟨j,h⟩) else 1

theorem select_abs (I : Finset (Fin p)) (u : I → Bool) (j : Fin p) : |selectSigns I u j| = 1 := by
  unfold selectSigns
  split
  · exact signB_abs _
  · simp

def shift (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ) (j : Fin p) (w : Vec n) :=
  poly (a j) (realized Y l w) / √(Dsize n p)

theorem split_product (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (t : Vec p) (I : Finset (Fin p)) (sp : 0 < σ) (w : Vec n)
    (pos : ∀ j ∈ I, 0 ≤ t j + shift Y l a j w) :
    ∏ j ∈ I, tailKernel σ (fitLinear Y j w) (t j+shift Y l a j w) =
      ∑ u : I → Bool,∫ x,cutProd Y l a (selectSigns I u) t I σ w x := by
  let f (j : I) (b : Bool) := ∫ x,
    cutDensity σ (signB b*fitLinear Y j w-shift Y l a j w) (t j) x
  rw [Finset.prod_subtype (p:=fun j => j ∈ I) I (fun j => Iff.rfl)]
  all_goals try exact (inferInstance : Fintype ↥I)
  have q : ∀ j : I,tailKernel σ (fitLinear Y j w) (t j+shift Y l a j w) = ∑ b,f j b :=
    fun j => split_tail sp _ _ _ (pos j j.property)
  simp_rw [q,Fintype.prod_sum f]
  apply sum_congr rfl
  intro u _
  rw [cut_prod_integral]
  apply prod_congr rfl
  intro j _
  simp [f,faceScore,selectSigns,j.property,shift]

end Cubic
end Uniform
end HD44.Six
