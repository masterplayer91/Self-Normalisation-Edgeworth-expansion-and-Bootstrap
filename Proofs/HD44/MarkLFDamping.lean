import HD44.MarkLFAnalytic
import HD44.RowNormalizer
import HD44.TiltPayment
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

def P2 (u v : ℝ) := phase ![u,v]
theorem p2 (u v x : ℝ) : P2 u v x = u*x+v*x^2 := by
  simp [P2,phase,Fin.sum_univ_two]

def realRow (a b x : ℝ) := a*core 4 x + b*((core 4 x)^2-1)
def row (z t : ℂ) (x : ℝ) :=
  z*(core 4 x:ℂ) + t*((core 4 x:ℂ)^2-1)

theorem cap4 (x : ℝ) : |core 4 x| ≤ 4 := cap_core (by norm_num) _
theorem capSq (x : ℝ) : |(core 4 x)^2-1| ≤ 17 := by
  have q := pow_le_pow_left₀ (abs_nonneg _) (cap4 x) 2
  rw [sq_abs] at q
  exact abs_le.mpr ⟨by nlinarith,by linarith⟩

theorem real_cap (a b x : ℝ) : |realRow a b x| ≤ |a| *4+|b| *17 := by
  unfold realRow
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (cap4 x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (capSq x) (abs_nonneg _))

theorem real_bd (a b : ℝ) : BD (realRow a b) := by
  have m := core_meas 4
  exact ⟨by unfold realRow;fun_prop,_,by positivity,real_cap a b⟩

theorem row_bound (z t : ℂ) : Bdd (row z t) := by
  have m := core_meas 4
  refine ⟨by unfold row;fun_prop,‖z‖*4+‖t‖*17,by positivity,?_⟩
  intro x
  unfold row
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (cap4 x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (capSq x) (norm_nonneg _))

theorem row_norm (z t : ℂ) (x : ℝ) :
    ‖Complex.exp (row z t x)‖ = exp (realRow z.re t.re x) := by
  simp [Complex.norm_exp,row,realRow,Complex.mul_re,←Complex.ofReal_pow]

theorem tilted_pair (hv : ν = W₁ ∨ ν = W₂) (z t : ℂ) :
    ‖∫ x,Complex.exp (row z t x) ∂(ν:Measure ℝ)‖ =
      ‖phi ((ν:Measure ℝ).tilted (realRow z.re t.re)) (P2 z.im t.im)‖ *
      Mill.Z (ν:Measure ℝ) (realRow z.re t.re) := by
  let g := realRow z.re t.re
  have h : (∫ x,Complex.exp (row z t x) ∂(ν:Measure ℝ)) =
    Complex.exp ((-t.im:ℝ)*Complex.I) *
    (Mill.Z (ν:Measure ℝ) g • phi ((ν:Measure ℝ).tilted g) (P2 z.im t.im)) := by
    rw [phi,remove_density (real_bd ..),←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [support_id (law_bound hv)] with x hx
    change core 4 x = x at hx
    rw [Complex.real_smul,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
    congr 1
    unfold row realRow
    rw [hx,p2]
    push_cast
    calc
      _ = (z.re+z.im*Complex.I)*(x:ℂ) + (t.re+t.im*Complex.I)*((x:ℂ)^2-1) := by
        rw [Complex.re_add_im,Complex.re_add_im]
      _ = _ := by ring
  have zp : 0 < Mill.Z (ν:Measure ℝ) g := integral_exp_pos ((real_bd z.re t.re).ex.int (ν:Measure ℝ))
  rw [h,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_smul,Real.norm_eq_abs,
    abs_of_pos zp,mul_comm]

end HD44.Six.MarkLF
