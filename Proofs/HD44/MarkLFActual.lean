import HD44.MarkLFNormalizer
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

def coreSlot (Y : Rows n p) (w : Vec n) (j : Fin p × Fin p) :=
  mu n p^2 * (gram (weighted (tiny Y) w) j.1 j.2 - gram (tiny Y) j.1 j.2)

def tailSlot (Y : Rows n p) (w : Vec n) (j : Fin p × Fin p) :=
  noiseSlot Y w j.1 j.2 - coreSlot Y w j

def marked (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (j : ι → Fin p × Fin p) (t : ι' → Fin p × Fin p) (w : Vec n) :=
  Complex.exp (Uniform.Cubic.pair
    (∑ m,θ m*fitLinear Y m w) (y*(∑ m,d m*fitLinear Y m w))) *
  (∏ r,(coreSlot Y w (j r):ℂ)) * (∏ r,(tailSlot Y w (t r):ℂ))

theorem head_eq (Y : Rows n p) (j : ι → Fin p × Fin p) (r : ι)
    (w : Vec n) (hw : ∀ i,core 4 (w i) = w i) :
    factor (headArr Y j) r w = (coreSlot Y w (j r) : ℂ) := by
  unfold factor coreSlot gram
  rw [←sum_sub_distrib,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  unfold quad headArr weighted
  rw [hw]
  push_cast
  ring

theorem tail_eq (Y : Rows n p) (t : ι' → Fin p × Fin p) (r : ι')
    (w : Vec n) (hw : ∀ i,core 4 (w i) = w i) :
    factor (tailArr Y t) r w = (tailSlot Y w (t r) : ℂ) := by
  rw [tailSlot,Complex.ofReal_sub,←exact_split Y t r w hw,head_eq Y t r w hw]
  ring

theorem linear_dot (Y : Rows n p) (θ : Vec p) (y : ℝ) (w : Vec n) :
    ∑ i,freq Y θ y i*w i = y*(∑ j,θ j*fitLinear Y j w) := by
  have e : signDir (fun _ => 1) θ = θ := by funext j;simp [signDir]
  simpa [freq,e] using linear_score Y (fun _ => 1) θ y w

theorem numerator_eq (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (w : Vec n) (hw : ∀ i,core 4 (w i) = w i) :
    numerator (phaseCoef Y θ d y) w =
    Complex.exp (Uniform.Cubic.pair (∑ m,θ m*fitLinear Y m w) (y*(∑ m,d m*fitLinear Y m w))) := by
  have q := linear_dot Y θ 1 w
  rw [one_mul] at q
  rw [←q,←linear_dot Y d y w,numerator,←Complex.exp_sum]
  congr 1
  simp only [row,hw,phaseCoef,Uniform.Cubic.pair,zero_mul,add_zero,add_mul,
    sum_add_distrib,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem marked_eq (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (j : ι → Fin p × Fin p) (t : ι' → Fin p × Fin p) :
    marked Y θ d y j t =ᵐ[sample ν n] transform (phaseCoef Y θ d y) (headArr Y j) (tailArr Y t) := by
  filter_upwards [support_sample (law_bound hv)] with w hw
  have e : totals (quad (tailArr Y t)) w = ∏ r,(tailSlot Y w (t r):ℂ) :=
    prod_congr rfl fun r _ => tail_eq Y t r w hw
  unfold transform marked
  rw [numerator_eq Y θ d y w hw,e]
  simp_rw [fun r => head_eq Y j r w hw]
  ring

theorem marked_int (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (j : ι → Fin p × Fin p) (t : ι' → Fin p × Fin p) :
    Integrable (marked Y θ d y j t) (sample ν n) := by
  have b := ((numerator_bdd (phaseCoef Y θ d y)).mul (totals_bdd (quad_bdd (tailArr Y t)))).mul
    (Bdd.prod (factor_bdd (headArr Y j)) univ)
  exact (b.int (sample ν n)).congr (marked_eq hv Y θ d y j t).symm

end HD44.Six.MarkLF
