import HD44.MarkLFRowMGF
import HD44.MarkLFSumMarks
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

def quad (F : ι → Fin n → ℝ) (j : ι) (i : Fin n) (x : ℝ) :=
  (F j i : ℂ)*((core 4 x:ℂ)^2-1)

omit [Fintype ι] in
theorem quad_bdd (F : ι → Fin n → ℝ) (j : ι) (i : Fin n) : Bdd (quad F j i) := by
  rw [show quad F j i = row 0 (F j i) by funext y;simp [quad,row]]
  exact row_bound ..

def factor (F : ι → Fin n → ℝ) (j : ι) (x : Vec n) :=
  ∑ i,quad F j i (x i)

omit [Fintype ι] in
theorem factor_bdd (F : ι → Fin n → ℝ) (j : ι) : Bdd (factor F j) :=
  Bdd.sum (h:=fun i (x : Vec n) => quad F j i (x i))
    (fun i => (quad_bdd F j i).comp (measurable_pi_apply i)) _

omit [Fintype ι'] in
theorem tail_cap (h : ∀ j,17 * (∑ i, |T j i|) ≤ A)
    (j : ι') (x : Vec n) : ∑ i,‖quad T j i (x i)‖ ≤ A := by
  refine le_trans ?_ (h j)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [quad,norm_mul,←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm (17:ℝ)]
  exact mul_le_mul_of_nonneg_left (capSq _) (abs_nonneg _)

def mix (F : ι → Fin n → ℝ) (u : ι → ℂ) (i : Fin n) :=
  ∑ j,u j*(F j i:ℂ)
def markSize (F : ι → Fin n → ℝ) (R : ℝ) (i : Fin n) :=
  R * (∑ j,|F j i|)

theorem mix_le (F : ι → Fin n → ℝ) {u : ι → ℂ} (hu : ∀ j, ‖u j‖ ≤ R) (i : Fin n) :
    |(mix F u i).re| ≤ markSize F R i := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le ..).trans ?_)
  rw [markSize,mul_sum]
  apply sum_le_sum
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _)

def numerator (Z : Fin n → ℂ) (x : Vec n) :=
  ∏ i,Complex.exp (row (Z i) 0 (x i))
def transform (Z : Fin n → ℂ) (F : ι → Fin n → ℝ) (T : ι' → Fin n → ℝ)
    (x : Vec n) := numerator Z x * totals (quad T) x * (∏ j,factor F j x)

theorem numerator_bdd (Z : Fin n → ℂ) : Bdd (numerator Z) :=
  Bdd.prod (h:=fun i (x : Vec n) => Complex.exp (row (Z i) 0 (x i)))
    (fun i => (row_bound (Z i) 0).ex.comp (measurable_pi_apply i)) _

theorem phase_factor (Z : Fin n → ℂ) (F : ι → Fin n → ℝ) (T : ι' → Fin n → ℝ)
    (u : ι → ℂ) (x : Vec n) :
    numerator Z x*totals (quad T) x*Complex.exp (∑ j,u j*factor F j x) =
    (∏ i,Complex.exp (row (Z i) (mix F u i) (x i)))*totals (quad T) x := by
  have e : ∑ j,u j*factor F j x = ∑ i,(mix F u i)*((core 4 (x i):ℂ)^2-1) := by
    simp only [factor,mul_sum,mix,sum_mul,quad,mul_assoc]
    rw [sum_comm]
  rw [e]
  simp only [numerator,row,zero_mul,add_zero,Complex.exp_sum,Complex.exp_add,prod_mul_distrib]
  ring

/-- The exact mixed transform with arbitrary repeated core and tail factors.
The real normalization is quadratic to leading order. The damping cost
does not charge the full squared real tilt. -/
theorem mixed (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂) (hg : gap ν c)
    (Z : Fin n → ℂ) (rp : 0 < R) (sm : ∀ i, markSize F R i ≤ 1)
    (an : 0 ≤ A) (cap : ∀ j,17 * (∑ i, |T j i|) ≤ A) :
    ‖∫ x,transform Z F T x ∂sample ν n‖ ≤
      exp ((Fintype.card ι' : ℝ) - (∑ i,loss c (Z i)) +
        ∑ i,cost (Z i).re (markSize F R i)) * A^Fintype.card ι' / R^Fintype.card ι := by
  have h := (numerator_bdd Z).mul (totals_bdd (quad_bdd T))
  have hc := extract (μ:=sample ν n) h (factor_bdd F) rp univ (B:=
      exp ((Fintype.card ι' : ℝ) - (∑ i,loss c (Z i)) +
        ∑ i,cost (Z i).re (markSize F R i)) * A^Fintype.card ι')
  rw [card_univ] at hc
  refine hc ?_
  intro u hu
  simp_rw [phase_factor]
  have hp (i) := (mix_le F hu i).trans (sm i)
  refine fitted_tail (F:=fun i x => Complex.exp (row (Z i) (mix F u i) x))
    (fun _ => ν) (fun i => (row_bound _ _).ex) (quad_bdd T) (fun i => loss_cap hg (Z i))
    (fun i => row_loss hg (Z i) _ (hp i)) (tail_cap cap) an ?_
  intro i
  simp_rw [row_norm]
  exact row_mgf hw hv (mix_le F hu i) (sm i) _

end HD44.Six.MarkLF
