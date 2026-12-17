import HD44.WTaylorNoise
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
open Correction
open Counts.SparseRank (noiseSlot order fitLinear)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {C G W M κ K L H c₀ g τ y : ℝ}
variable {P : RowLaw p} {θ d : Vec p} {I : Finset (Fin p)}
variable {ν : ProbabilityMeasure ℝ} {Y : Rows n p}
variable {ι : Type} [Fintype ι]


/-- The lower Taylor mask keeps exactly those words with fewer than four
marked slots, including the empty word. -/
theorem lower_core (fitted : Fitted M κ K L 3 c₀ g τ)
    (rate : goalRate n p < τ)
    (reg : Regular P M Y) (std : standardRows P) (law : spectralBounds P κ K)
    (hv : ν = W₁ ∨ ν = W₂)
    (ne : I.Nonempty) (io : I.card ≤ order n p) (ord : (I.card:ℝ)^3 * eps n p ≤ 1)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hd : On d I) (unit : ∑ j,d j^2 = 1)
    (lo : |y| ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3)
    {q : ι → ℕ} (qs : ∀ i, q i ≤ 3)
    (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) :
    ‖lowerTaylor Y θ d y ν z j‖ ≤
      exp (quadratic Y θ/2 - g*y^2 + kPrice M L*I.card + (1+factorPrice 3 M K L)^3*(∑ i,‖z i‖)) := by
  have fp : 0 ≤ factorPrice 3 M K L := by unfold factorPrice;positivity
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have kd := one_le_mul_of_one_le_of_one_le ku (size_lb (n:=n) (p:=p))
  rw [lowerTaylor,exp_add]
  refine sum_all_words (N:=4) (w:=fun i => ‖z i‖) (C:=(1+factorPrice 3 M K L)^3)
    (G:=exp (quadratic Y θ/2 - g*y^2 + kPrice M L*I.card))
    (lowerWord Y θ d y ν z j) (fun i => norm_nonneg (z i)) (exp_pos _).le (by positivity) ?_
  intro l _ f
  unfold lowerWord
  split
  · rename_i deg
    have len : (Fintype.card (wordSlots q f):ℝ) ≤ 3*((I.card:ℝ)*Dsize n p) := by
      have small : (Fintype.card (wordSlots q f):ℝ) ≤ 3 := by
        exact_mod_cast (show Fintype.card (wordSlots q f) ≤ 3 by omega)
      exact small.trans (le_mul_of_one_le_right (by norm_num) kd)
    have hh := noise_all fitted rate (by norm_num) reg std law hv ne io ord ht tp hd unit lo (place j f) len
    have step : factorPrice 3 M K L ^ Fintype.card (wordSlots q f) ≤
        (1+factorPrice 3 M K L)^(3*l) :=
      (pow_le_pow_left₀ fp (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right fp) (word_size qs f))
    rw [norm_mul,norm_prod,←pow_mul,mul_comm (∏ i,‖z (f i)‖)]
    exact mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left step (exp_nonneg _)))
      (by positivity)
  · rw [norm_zero]
    positivity

end HD44.Six.MarkLF
