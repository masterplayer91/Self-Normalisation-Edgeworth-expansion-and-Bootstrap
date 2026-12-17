import HD44.MarkLFTaylorEstimate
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

def mg (Y : Rows n p) (θ d : Vec p) (y : ℝ) (w : Vec n) : ℂ :=
  Complex.exp (Uniform.Cubic.pair
    (∑ m,θ m*fitLinear Y m w) (y*(∑ m,d m*fitLinear Y m w)))

def polynomial (Y : Rows n p) (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p)
    (w : Vec n) : ℂ :=
  ∑ i,z i * ∏ s,(noiseSlot Y w (j i s).1 (j i s).2:ℂ)

theorem power_word (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p)
    (l : ℕ) (w : Vec n) :
    mg Y θ d y w * polynomial Y z j w ^ l =
    ∑ f : Fin l → ι,(∏ i,z (f i))*noiseBlock Y θ d y (place j f) w := by
  have tmp : polynomial Y z j w ^ l =
      ∏ _i : Fin l,∑ i,z i * ∏ s,(noiseSlot Y w (j i s).1 (j i s).2:ℂ) := by
    simp [polynomial]
  rw [tmp,Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro f _
  unfold noiseBlock wordSlots place mg
  rw [Fintype.prod_sigma,prod_mul_distrib]
  ring

theorem power_word_int (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) (l : ℕ) :
    Integrable (fun w => mg Y θ d y w * polynomial Y z j w ^ l) (sample ν n) := by
  simp_rw [power_word]
  exact integrable_finset_sum _ (fun _ _ => (noise_integrable hv _ _ _ _ _).const_mul _)

theorem power_word_avg (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) (l : ℕ) :
    ∫ w, mg Y θ d y w * polynomial Y z j w ^ l ∂sample ν n =
    ∑ f : Fin l → ι,(∏ i,z (f i))*∫ w,noiseBlock Y θ d y (place j f) w ∂sample ν n := by
  simp_rw [power_word]
  rw [integral_finset_sum _ (fun _ _ => (noise_integrable hv _ _ _ _ _).const_mul _)]
  simp_rw [integral_const_mul]

end HD44.Six.MarkLF
