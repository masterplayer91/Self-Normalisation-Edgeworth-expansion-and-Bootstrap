import HD44.MarkLFLowCut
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

variable {c₀ : ℝ}
def Fitted (M κ K L H c₀ g τ : ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
  ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
  ∀ ν, (ν = W₁ ∨ ν = W₂) →
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
  ∀ θ d : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
    On d I → ∑ j,d j^2 = 1 →
  ∀ y : ℝ, |y| ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'], (Fintype.card ι:ℝ) ≤ H*((I.card:ℝ)*Dsize n p) →
  ∀ (j : ι → Fin p × Fin p) (t : ι' → Fin p × Fin p) (A : ℝ),
    0 ≤ A → (∀ r,bigSquares Y (t r).1 ≤ A) → (∀ r,bigSquares Y (t r).2 ≤ A) →
    ‖∫ w,marked Y θ d y j t w ∂sample ν n‖ ≤
      exp (quadratic Y θ/2 - g*y^2 + kPrice M L*I.card +
        markPrice M K L*Fintype.card ι + Fintype.card ι') *
      (H*I.card*eps n p)^Fintype.card ι * (34*A)^Fintype.card ι'

/-- The mixed estimate in §4 for the fitted experiment. Uniform constants are
chosen before both dimensions, both laws, and all placements of the marks. -/
theorem uniform_mixed (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (hp : 1 ≤ H) (c₀ : ℝ) :
    ∃ g : ℝ, 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧ Fitted M κ K L H c₀ g τ := by
  obtain ⟨c,cp,gap⟩ := common_gap
  let B := max 1 (4*(4+2*M)/κ)
  have bu : 1 ≤ B := le_max_left ..
  have bp := zero_lt_one.trans_le bu
  have fund : 4*(4+2*M) ≤ κ*B := by
    rw [mul_comm κ]
    exact (div_le_iff₀ kp).mp (le_max_right ..)
  obtain ⟨τ₁,p₁,h₁⟩ := low_cut c₀ L
  obtain ⟨τ₂,p₂,h₂⟩ := one_cutoff mn kp (le_refl (0:ℝ)) zero_lt_one 1 1
  refine ⟨c*κ/(4*B),by positivity,min τ₁ (min τ₂ (Mill.limit 1 M K)),
    lt_min p₁ (lt_min p₂ (Mill.limit_pos _ _ _ mn)),?_⟩
  intro n p hn hp' rate P Y std law des ν hv I ne io θ d ht tp hd unit y lo ι ι' i1 i2 len j t A an a1 a2
  obtain ⟨r₁,r'⟩ := lt_min_iff.mp rate
  obtain ⟨r₂,r₃⟩ := lt_min_iff.mp r'
  obtain ⟨km,kd,ord,sm,sz⟩ := h₁ n p r₁ I ne io
  obtain ⟨_,_,_,_,_,room,_⟩ := h₂ n p r₂ I.card (by exact_mod_cast ne.card_pos) io
  exact mixed_fit hv (gap ν hv) (reg_of_limit mn zero_lt_one std r₃ des) law kn ne ht ln tp
    km kd ord sm hd unit room (sz y lo) bu fund hp len j t an a1 a2

end HD44.Six.MarkLF
