import HD44.MarkLFTaylorPower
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

variable {q : ι → ℕ}

def lowerWord (Y : Rows n p) (θ d : Vec p) (y : ℝ) (ν : ProbabilityMeasure ℝ)
    (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) (l : ℕ) (f : Fin l → ι) : ℂ :=
  if Fintype.card (wordSlots q f) < 4 then
    (∏ i,z (f i)) * ∫ w,noiseBlock Y θ d y (place j f) w ∂sample ν n
  else 0

def lowerTaylor (Y : Rows n p) (θ d : Vec p) (y : ℝ) (ν : ProbabilityMeasure ℝ)
    (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) : ℂ :=
  ∑ l ∈ range 4, (∑ f, lowerWord Y θ d y ν z j l f)/(l.factorial:ℂ)

def expPartial (N : ℕ) (x : ℂ) : ℂ := ∑ l ∈ range N,x^l/(l.factorial:ℂ)

theorem word_min (h : ∀ i,1 ≤ q i) {l : ℕ} (f : Fin l → ι) :
    l ≤ Fintype.card (wordSlots q f) := by
  unfold wordSlots
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact le_trans (by simp : l ≤ ∑ _i : Fin l,(1:ℕ)) (sum_le_sum fun i _ => h (f i))

theorem split_taylor (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) (qp : ∀ i, 1 ≤ q i)
    {N : ℕ} (np : 4 ≤ N) :
    (∫ w, mg Y θ d y w * expPartial N (polynomial Y z j w) ∂sample ν n) -
      lowerTaylor Y θ d y ν z j = higherTaylor Y θ d y ν z j N := by
  have low : lowerTaylor Y θ d y ν z j =
      ∑ l ∈ range N, (∑ f, lowerWord Y θ d y ν z j l f)/(l.factorial:ℂ) := by
    apply sum_subset (range_mono np)
    intro l _ hl
    have h : 4 ≤ l := le_of_not_gt (mt mem_range.mpr hl)
    have h' (f : Fin l → ι) := not_lt.mpr (h.trans (word_min qp f))
    simp only [lowerWord,h',if_false,sum_const_zero,zero_div]
  rw [sub_eq_iff_eq_add,low,higherTaylor,←sum_add_distrib]
  simp_rw [expPartial,mul_sum,←mul_div_assoc]
  rw [integral_finset_sum _ (fun l _ => (power_word_int hv Y θ d y z j l).div_const _)]
  apply sum_congr rfl
  intro l _
  rw [integral_div,power_word_avg hv,←add_div,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro f _
  by_cases h : 4 ≤ Fintype.card (wordSlots q f)
  · simp only [higherWord,lowerWord,h,if_false,if_true,add_zero,zero_add,not_lt.mpr h]
  · simp only [higherWord,lowerWord,h,if_false,if_true,add_zero,zero_add,lt_of_not_ge h]

end HD44.Six.MarkLF
