import HD44.LaplaceReduction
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

def Tilts (n : ℕ) (I : Finset (Fin p)) (L : ℝ) (θ : (I → Bool) → Vec p) :=
  ∀ u, On (θ u) I ∧ (∀ j ∈ I,1 ≤ θ u j) ∧
    ∑ j, θ u j^2 ≤ L*((I.card:ℝ)*Dsize n p)

def flat (I : Finset (Fin p)) : (I → Bool) → Vec p :=
  fun _ j => if j ∈ I then 1 else 0

theorem flat_tilts (n : ℕ) [NeZero n] (I : Finset (Fin p)) :
    Tilts n I 1 (flat I) := by
  intro u
  refine ⟨fun j hj => by simp [flat,hj],fun j hj => by simp [flat,hj],?_⟩
  have e : ∑ j,flat I u j^2 = (I.card:ℝ) := by
    rw [sum_on (I:=I) (d:=fun j => flat I u j^2) (by intro j h;simp [flat,h])]
    simp [flat]
  rw [e,one_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) size_lb

/-- The absolute-value kernel on the fitted chart reduces to a sum of
low-frequency integrals. No separate spatial tail hypothesis is needed. -/
theorem uniform_laplace_block (mn : 0 ≤ M) (kp : 0 < κ) (cn : 0 < C) (cp : 0 < c₀)
    (ln : 0 ≤ L) (un : 0 ≤ U) (gn : 0 ≤ G) (tu : 1 ≤ T) (dp : 0 < d₀) :
    ∃ J : ℝ, 1 ≤ J ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ U → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ (I : Finset (Fin p)), I.Nonempty → I.card ≤ order n p →
    ∀ q, Location n p q T →
    ∀ (ι : Type) [Fintype ι] (l : Labels ι p),
    let σ := scaleB n p I.card J q
    let h := heightB n p I.card J
    let b := blockExponent n p I.card T κ
    0 < σ ∧ σ ≤ 1 ∧ 0 < h ∧ σ*h = blurWidth n p I.card q ∧
      b + log (8*I.card) ≤ h^2/2 ∧ MeasurableSet (chart Y l 51) ∧
      (sample ν n).real (chart Y l 51)ᶜ ≤ exp (-b)/4 ∧
    ∀ (a : Fin p → ι → ℝ), (∀ j, ∑ i, |a j i| ≤ C) →
    ∀ θ, Tilts n I L θ → ∀ (t : Vec p) (r : ℝ), (∀ j ∈ I,d₀ ≤ t j + r) →
    |kernelBlock (sample ν n) (fitLinear Y) (faceThreshold Y l a t) I (chart Y l 51) σ r -
      absoluteLow Y l a θ (fun j => t j + r) ν σ c₀| ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨J,jp,τ,tp,hd⟩ := weighted_inversion mn kp cn cp ln un
    (show 0 ≤ G+1 by positivity) tu
  obtain ⟨δ,ds,split⟩ := uniform_sign_split C dp
  refine ⟨J,jp,min τ δ,lt_min tp ds,?_⟩
  intro n p hn hp rate P Y std law des ν hv I ine io q loc ι inst l
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp rate
  obtain ⟨sp,su,hp',w,tail,mc,rare,hi⟩ := hd n p r₁ P Y std law des ν hv I ine io q loc ι l
  refine ⟨sp,su,hp',w,tail,mc,rare,?_⟩
  intro a ca θ hθ t r ht
  rw [split n p r₂ Y ι l a ca t I _ sp ν r ht]
  apply absolute_remainder
  intro u
  obtain ⟨onI,high,eng⟩ := hθ u
  have tpos (j) (hj : j ∈ I) : 0 ≤ t j+r := dp.le.trans (ht j hj)
  exact signed_remainder hv onI high sp (hi _ _ 0 (select_abs I u) onI eng
    (by simp) a ca _ (posWeight_meas I (θ u) (fun j => t j+r))
    (posWeight_norm high tpos)).2

end Cubic
end Uniform
end HD44.Six
