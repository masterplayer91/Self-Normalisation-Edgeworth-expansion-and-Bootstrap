import HD44.MarkLFIncidence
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

/-- Fitted exponential, finite truncation: discarding every monomial of degree at least four
costs one copy of the rate and one weighted sum of deterministic column costs.
All incidences count repeated labels, including repeated diagonal labels. -/
theorem truncated_exponential (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (hp : 1 ≤ H) (c₀ : ℝ) :
    ∃ g : ℝ, 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 →
    ∀ y : ℝ, |y| ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
    ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i,1 ≤ q i) → (∀ i,q i ≤ 3) →
    ∀ (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) (N : ℕ), 4 ≤ N →
      3*(N:ℝ) ≤ H*((I.card:ℝ)*Dsize n p) →
    ∀ (B : ℝ) (ρ : Fin p → ℝ), (∀ r,0 ≤ ρ r) →
      ∑ i,‖z i‖ ≤ B → (∀ r, ∑ i,‖z i‖ * multiplicity (j i) r ≤ B*ρ r) →
    ‖(∫ w, mg Y θ d y w * expPartial N (polynomial Y z j w) ∂sample ν n) -
      lowerTaylor Y θ d y ν z j‖ ≤
      exp (quadratic Y θ/2 - g*y^2 + kPrice M L*I.card +
        (1+factorPrice H M K L)^3*(2*B)) * budget Y I ρ M := by
  obtain ⟨g,gp,τ,tt,a⟩ := uniform_higherTaylor mn kp kn ln hp c₀
  refine ⟨g,gp,τ,tt,?_⟩
  intro n p hn hp' rate P Y std law des ν hv I ne io θ d ht tp hd unit y lo ι i1 q qp qs z j N np len
    B ρ rp mass inc
  have bp := (sum_nonneg (s:=univ) fun i _ => norm_nonneg (z i)).trans mass
  have pay := incidence_charge Y I M z j bp inc
  have le := budget_ge Y I rp M
  have ip : 0 < (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have ud : 0 < budget Y I ρ M := (mul_pos (pow_pos ip _) goal_pos).trans_le le
  rw [split_taylor hv Y θ d y z j qp np,exp_add,mul_right_comm]
  exact a n p rate P Y std law des ν hv I ne io θ d ht tp hd unit y lo ι q qs z j N len
    B _ ud le mass pay

end HD44.Six.MarkLF
