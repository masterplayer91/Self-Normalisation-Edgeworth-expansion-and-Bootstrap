import HD44.DensityIdentity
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

def lowDensity (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ x : Vec p) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (σ c₀ : ℝ) :=
  (∫ v in (outside n I c₀)ᶜ,inversion Y l a s θ x ν I σ v) / ((2*Real.pi : ℝ):ℂ)^I.card

/-- The actual fitted smoothed density is approximated by the integral inside
the low-frequency ball, to arbitrary exponential accuracy, uniformly. -/
theorem uniform_density_reduction (mn : 0 ≤ M) (kp : 0 < κ) (cn : 0 < C) (cp : 0 < c₀)
    (ln : 0 ≤ L) (un : 0 ≤ U) (gn : 0 ≤ G) (tu : 1 ≤ T) :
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
    ∀ (s θ x : Vec p), (∀ j, |s j| = 1) → On θ I →
      ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → 0 ≤ ∑ j,θ j*x j →
    ∀ a : Fin p → ι → ℝ, (∀ j, ∑ i, |a j i| ≤ C) →
    IntegrableOn (inversion Y l a s θ x ν I σ) (outside n I c₀)ᶜ ∧
    ‖(smoothDensity Y l a s x ν I σ : ℂ) - lowDensity Y l a s θ x ν I σ c₀‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨J,jp,τ,pos,h⟩ := fitted_inversion mn kp cn cp ln un gn tu
  refine ⟨J,jp,τ,pos,?_⟩
  intro n p hn hp rate P Y std law des ν hv I ine io q loc ι inst l
  obtain ⟨sp,su,hp',w,tail,mc,rare,b⟩ := h n p rate P Y std law des ν hv I ine io q loc ι l
  refine ⟨sp,su,hp',w,tail,mc,rare,?_⟩
  intro s θ x ss ht tp tx a ca
  obtain ⟨i,e⟩ := density_remainder hv Y l a s x ht sp (b s θ x ss ht tp tx a ca).2
  refine ⟨i,?_⟩
  have pi := Real.two_le_pi
  have base : 1 ≤ ‖((2*Real.pi:ℝ):ℂ)^I.card‖ := by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact one_le_pow₀ (by linarith)
  have nz := norm_pos_iff.mp (zero_lt_one.trans_le base)
  rw [Complex.ofReal_mul,Complex.ofReal_pow,mul_comm] at e
  unfold lowDensity
  have id (x y z : ℂ) (hz : z ≠ 0) : x - y / z = (x*z-y)/z := by
    rw [sub_div,mul_div_cancel_right₀ _ hz]
  rw [id _ _ _ nz,norm_div]
  exact (div_le_self (norm_nonneg _) base).trans e

end Cubic
end Uniform
end HD44.Six
