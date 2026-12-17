import HD44.GaussianKernel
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

variable {V : ℝ} {e : Fin p → ℝ} {φ : Sheet p}

def blockExponent (n p k : ℕ) (T κ : ℝ) :=
  (massCost T κ + 5) * ((k:ℝ)*Dsize n p)

def blurWidth (n p k : ℕ) (q : ℝ) := (k:ℝ)^100 * goalRate n p / q

theorem tail_allocation {k : ℕ} (kp : 0 < k)
    (cut : b + log (8*k) ≤ h^2/2) :
    (k:ℝ) * (2*exp (-(h^2/2))) ≤ exp (-b)/4 := by
  have kpos : (0:ℝ) < k := by exact_mod_cast kp
  have eq := exp_le_exp.mpr (show log (8*k) + -(h^2/2) ≤ -b by linarith)
  rw [exp_add, exp_log (by positivity : (0:ℝ) < 8*k)] at eq
  linarith

/-- Open analytic input. All bounds are on iterated integrals with fixed
width, or on the probability of leaving the chart. -/
def KernelEstimate (μ : Measure Ω) (X G : Fin p → Ω → ℝ) (n : ℕ) (F : Mat p)
    (q A T κ V : ℝ) (e : Fin p → ℝ) (φ : Sheet p) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    let b := blockExponent n p I.card T κ
    let w := blurWidth n p I.card q
    let allowance := A^(2*I.card) * (V + ∑ j ∈ I,e j) * joint (table F q) I + exp (-b)/2
    ∃ (ch : Set Ω) (σ h : ℝ), MeasurableSet ch ∧ 0 < σ ∧ 0 < h ∧ σ*h = w ∧
      b + log (8*I.card) ≤ h^2/2 ∧ μ.real chᶜ ≤ exp (-b)/4 ∧
      φ I - allowance ≤ kernelBlock μ X G I ch σ (2*w) ∧
      kernelBlock μ X G I ch σ (-(2*w)) ≤ φ I + allowance

theorem integral_of_kernel {X D G : Fin p → Ω → ℝ}
    (mx : ∀ j, Measurable (X j)) (mg : ∀ j, Measurable (G j))
    (exactD : ∀ j x, D j x = |X j x|)
    (test : KernelEstimate μ X G n F q A T κ V e φ) :
    IntegralEstimate μ D G n F q A T κ V e φ := by
  intro I ne small
  obtain ⟨ch,σ,h,mc,sp,hp,w,cut,rare,lo,hi⟩ := test I ne small
  have tail := tail_allocation ne.card_pos cut
  obtain ⟨l,u⟩ := gaussian_bracket (μ:=μ) (G:=G) ch exactD I sp.le hp.le
  rw [kernel_exact mc mx mg, mul_assoc,w] at l u
  change |μ.real (hit D G I) - φ I| ≤ _
  unfold localError
  unfold blockExponent at lo hi tail rare
  exact abs_le.mpr ⟨by linarith only [l,lo,tail,rare],by linarith only [u,hi,tail,rare]⟩

def fitLinear (Y : Rows n p) (j : Fin p) (ξ : Vec n) : ℝ :=
  (∑ i, weighted (trim Y) ξ i j)/√(n:ℝ)

def popLinear (n p : ℕ) (j : Fin p) (Y : Rows n p) : ℝ :=
  (∑ i, trim Y i j)/√(n:ℝ)

theorem fit_abs (Y : Rows n p) (j : Fin p) (ξ : Vec n) :
    runNumer Y j ξ = |fitLinear Y j ξ| := by
  rw [runNumer,numer,fitLinear,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem pop_abs (j : Fin p) (Y : Rows n p) :
    obsNumer n p j Y = |popLinear n p j Y| := by
  rw [obsNumer,Correction.score,popLinear,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem fit_meas (Y : Rows n p) (j : Fin p) : Measurable (fitLinear Y j) := by
  unfold fitLinear weighted
  fun_prop

theorem pop_meas (j : Fin p) : Measurable (popLinear n p j) := by
  have tr := Winner.trim_meas (n:=n) (p:=p)
  unfold popLinear
  fun_prop
end SparseRank
end Counts
end HD44.Six
