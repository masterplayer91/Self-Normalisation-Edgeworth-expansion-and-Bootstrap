import HD44.MarkLFTaylorMass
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

/-- Incidence-weighted absolute convergence estimate, uniform in the truncation. -/
theorem sum_words {v w : ι → ℝ} {N : ℕ} (V : (l : ℕ) → (Fin l → ι) → ℂ)
    (wp : ∀ i,0 ≤ w i) (vp : ∀ i,0 ≤ v i)
    (bp : 0 ≤ B) (gp : 0 ≤ G) (cn : 0 ≤ C)
    (up : 0 < U) (eu : A ≤ U)
    (mass : ∑ i,w i ≤ B) (cost : ∑ i,w i * v i ≤ B*U)
    (term : ∀ l < N, ∀ f, ‖V l f‖ ≤ G*C^l*((∏ i,w (f i))*(A+∑ i,v (f i)))) :
    ‖∑ l ∈ range N,(∑ f,V l f)/(l.factorial:ℂ)‖ ≤ G*U*exp (C*(2*B)) := by
  apply le_trans (norm_sum_le ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ C*(2*B)) N) (by positivity : 0 ≤ G*U))
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [norm_div,Complex.norm_natCast,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le ..).trans ((sum_le_sum (fun f _ => term l (mem_range.mp hl) f)).trans ?_)
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (fee_sum wp vp up eu mass cost l)
    (by positivity : 0 ≤ G*C^l)).trans_eq ?_
  rw [mul_pow]; ring

variable {q : ι → ℕ}
def higherWord (Y : Rows n p) (θ d : Vec p) (y : ℝ) (ν : ProbabilityMeasure ℝ)
    (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) (l : ℕ) (f : Fin l → ι) : ℂ :=
  if 4 ≤ Fintype.card (wordSlots q f) then
    (∏ i,z (f i)) * ∫ w,noiseBlock Y θ d y (place j f) w ∂sample ν n
  else 0

def higherTaylor (Y : Rows n p) (θ d : Vec p) (y : ℝ) (ν : ProbabilityMeasure ℝ)
    (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) (N : ℕ) : ℂ :=
  ∑ l ∈ range N, (∑ f, higherWord Y θ d y ν z j l f)/(l.factorial:ℂ)

end HD44.Six.MarkLF
