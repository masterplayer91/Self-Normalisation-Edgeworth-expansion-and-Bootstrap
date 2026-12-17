import HD44.MarkLFTaylorTail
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

/-- High marked degrees in the fitted Taylor integral of any cubic polynomial.
The price is exponential in its coefficient mass and linear in the incidence budget. -/
theorem uniform_higherTaylor (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (hp : 1 ≤ H) (c₀ : ℝ) :
    ∃ g : ℝ, 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 →
    ∀ y : ℝ, |y| ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
    ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i,q i ≤ 3) →
    ∀ (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) (N : ℕ),
      3*(N:ℝ) ≤ H*((I.card:ℝ)*Dsize n p) →
    ∀ B U : ℝ, 0 < U → (I.card:ℝ)^4 * goalRate n p ≤ U →
      ∑ i,‖z i‖ ≤ B → ∑ i,‖z i‖*((4+2*M)^2*labelFee Y (j i)) ≤ B*U →
    ‖higherTaylor Y θ d y ν z j N‖ ≤
      exp (quadratic Y θ/2 - g*y^2 + kPrice M L*I.card) *
        U * exp ((1+factorPrice H M K L)^3*(2*B)) := by
  obtain ⟨g,gp,τ,tt,a⟩ := uniform_noise_tail mn kp kn ln hp c₀
  refine ⟨g,gp,τ,tt,?_⟩
  intro n p hn hp' rate P Y std law des ν hv I ne io θ d ht tp hd unit y lo ι i1 q qs z j N len
    B U up eu mass cost
  have fp : 0 ≤ factorPrice H M K L := by
    have h := zero_lt_one.trans_le hp
    unfold factorPrice;positivity
  have bp := (sum_nonneg (s:=univ) fun i _ => norm_nonneg (z i)).trans mass
  have rp : 0 ≤ goalRate n p := by unfold goalRate;positivity
  unfold higherTaylor
  apply sum_words _ (fun i => norm_nonneg (z i))
    (fun i => mul_nonneg (sq_nonneg (4+2*M)) (fee_nn Y (j i)))
    bp (exp_pos _).le (by positivity) up eu mass cost
  intro l lt f
  have fp' := fee_nn Y (place j f)
  rw [←mul_sum,←word_fee Y j f]
  unfold higherWord
  split
  · rename_i deg
    have ws := (word_size qs f).trans (Nat.mul_le_mul_left 3 lt.le)
    have bound : (Fintype.card (wordSlots q f):ℝ) ≤ H*((I.card:ℝ)*Dsize n p) :=
      le_trans (by exact_mod_cast ws : (Fintype.card (wordSlots q f):ℝ) ≤ 3*(N:ℝ)) len
    have hh := a n p rate P Y std law des ν hv I ne io θ d ht tp hd unit y lo _ (place j f)
      deg bound
    rw [norm_mul,norm_prod]
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ∏ i, ‖z (f i)‖)).trans ?_
    rw [←pow_mul]
    have step : factorPrice H M K L ^ Fintype.card (wordSlots q f) ≤
        (1+factorPrice H M K L)^(3*l) :=
      (pow_le_pow_left₀ fp (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right fp) (word_size qs f))
    rw [←mul_assoc, mul_comm (∏ i,‖z (f i)‖), mul_assoc]
    gcongr
  · rw [norm_zero]
    positivity

end HD44.Six.MarkLF
