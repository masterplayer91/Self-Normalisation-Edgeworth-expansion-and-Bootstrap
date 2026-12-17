import HD44.MarkLFTruncated
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
variable {ν : ProbabilityMeasure ℝ}

variable [Fintype ι] [Fintype ι']
variable {Z : Fin n → ℂ} {F : ι → Fin n → ℝ} {T : ι' → Fin n → ℝ}

open Correction
open Counts.SparseRank (noiseSlot order)
variable [NeZero n] [NeZero p] {Y : Rows n p} {I : Finset (Fin p)} {d θ : Vec p}
variable {m D y U G H : ℝ}
set_option linter.unusedSectionVars false

open Counts.SparseRank (fitLinear)

variable {c₀ g τ : ℝ}

/-- Taylor powers from zero through and including the prescribed ceiling. -/
def cutoff (H : ℝ) (I : Finset (Fin p)) (n : ℕ) :=
  ⌈H*((I.card:ℝ)*Dsize n p)⌉₊ + 1

theorem cutoff_sizes (hp : 3 ≤ H) (ne : I.Nonempty) :
    4 ≤ cutoff H I n ∧
    3*(cutoff H I n:ℝ) ≤ 3*(H+2)*((I.card:ℝ)*Dsize n p) := by
  have ip : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have kd := one_le_mul_of_one_le_of_one_le ip (size_lb (n:=n) (p:=p))
  have low := hp.trans (le_mul_of_one_le_right (show 0 ≤ H by linarith) kd)
  have ceil := low.trans (Nat.le_ceil _)
  have high := Nat.ceil_lt_add_one (le_trans (by norm_num : (0:ℝ) ≤ 3) low)
  unfold cutoff
  constructor
  · have a : 3 ≤ ⌈H*((I.card:ℝ)*Dsize n p)⌉₊ := by exact_mod_cast ceil
    omega
  · push_cast; linarith only [kd,high]

theorem ceiling_estimate (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (hp : 3 ≤ H) (c₀ B : ℝ) :
    ∃ C g : ℝ, 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 →
    ∀ y : ℝ, |y| ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
    ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i,1 ≤ q i) → (∀ i,q i ≤ 3) →
    ∀ (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p),
    ∀ ρ : Fin p → ℝ, (∀ r,0 ≤ ρ r) →
      ∑ i,‖z i‖ ≤ B*I.card →
      (∀ r, ∑ i,‖z i‖ * multiplicity (j i) r ≤ B*I.card*ρ r) →
    ‖(∫ w, mg Y θ d y w * expPartial (cutoff H I n) (polynomial Y z j w) ∂sample ν n) -
      lowerTaylor Y θ d y ν z j‖ ≤
      exp (quadratic Y θ/2 - g*y^2 + C*I.card) * budget Y I ρ M := by
  have hp' : 1 ≤ 3*(H+2) := by linarith
  obtain ⟨g,gp,τ,tt,a⟩ := truncated_exponential mn kp kn ln hp' c₀
  refine ⟨kPrice M L + (1+factorPrice (3*(H+2)) M K L)^3*(2*B),g,gp,τ,tt,?_⟩
  intro n p hn hp' rate P Y std law des ν hv I ne io θ d ht tp hd unit y lo ι i1 q qp qs z j
    ρ rp mass inc
  have sz := cutoff_sizes (n:=n) hp ne
  refine (a n p rate P Y std law des ν hv I ne io θ d ht tp hd unit y lo ι q qp qs z j _ sz.1
    sz.2 _ ρ rp mass inc).trans_eq ?_
  congr 2
  ring

end HD44.Six.MarkLF
