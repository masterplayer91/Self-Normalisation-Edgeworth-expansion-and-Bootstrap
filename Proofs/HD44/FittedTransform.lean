import HD44.RowNormalizer
import HD44.TiltPayment
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {l : Labels ι p} {hw : Weight ν} {b : Base ι} {a : Tensor ι n}
  {Ω : Type} [MeasurableSpace Ω] {X : Ω → Vec n}

def tiltEnergy (α : Vec n) := ∑ i,(α i)^2
def fourier (Y : Rows n p) (l : Labels ι p) (r t : ι → ℝ) (u α : Vec n)
    (ν : ProbabilityMeasure ℝ) :=
  ∫ w, exp (∑ i, α i*w i) • restricted Y l 51 r t u w ∂sample ν n

theorem tilt_identity (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂)
    (Y : Rows n p) (l : Labels ι p) (r t : ι → ℝ) (u α : Vec n) :
    ‖fourier Y l r t u α ν‖ =
      Mill.Z (sample ν n) (tiltScore α) *
      ‖∫ w, restricted Y l 51 r t u w ∂rows ν hw α‖ := by
  have zp : 0 < Mill.Z (sample ν n) (tiltScore α) := integral_exp_pos ((score_bd α).ex.int (sample ν n))
  have eq : fourier Y l r t u α ν =
    Mill.Z (sample ν n) (tiltScore α) • (∫ w, restricted Y l 51 r t u w ∂rows ν hw α) := by
    rw [rows_eq_tilt hw hv,remove_density (score_bd α)]
    apply integral_congr_ae
    filter_upwards [support_sample (n:=n) (law_bound hv)] with w h
    simp only [tiltScore,Mill.total,lin,h]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos zp]

theorem tilted_chart (hv : ν = W₁ ∨ ν = W₂) (reg : Regular P M Y)
    (l : Labels ι p) (sc : mu n p * (coreBound n p M + R) ≤ 1) (b : ℝ)
    (hw : Weight ν) (α : Vec n) :
    Mill.Z (sample ν n) (tiltScore α) * (rows ν hw α).real (chart Y l 51)ᶜ ≤
      exp (-b + 64*tiltEnergy α) + 2*(p:ℝ)^2*exp (b-R) := by
  rw [rows_eq_tilt hw hv]
  refine (event_payment (score_bd α) _ (chart_meas Y l 51).compl b).trans ?_
  apply add_le_add
  · have z := bound_Z hw hv (fun i => 2*α i)
    have eq : tiltScore (fun i => 2*α i) = fun w => 2*tiltScore α w :=
      funext (double_score α)
    rw [eq,show 16*(∑ i,(2*α i)^2) = 64*tiltEnergy α by
      simp only [tiltEnergy,mul_pow,←mul_sum];ring] at z
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left z (exp_pos _).le
  · refine (mul_le_mul_of_nonneg_right (chart_exception hw hv reg l sc) (exp_pos b).le).trans_eq ?_
    rw [mul_assoc,←exp_add,neg_add_eq_sub]

theorem fitted_transform (hv : ν = W₁ ∨ ν = W₂) (reg : Regular P M Y)
    (sc : mu n p * (coreBound n p M + R) ≤ 1) (b : ℝ)
    (dec : Decay ν hw α Y l r t u (51+128) L) :
    ‖fourier Y l r t u α ν‖ ≤
      exp (16*tiltEnergy α - L) +
        (exp (-b + 64*tiltEnergy α) + 2*(p:ℝ)^2*exp (b-R))*withinCost (51+256) r := by
  rw [tilt_identity hw hv]
  have zp : 0 < Mill.Z (sample ν n) (tiltScore α) :=
    integral_exp_pos ((score_bd α).ex.int _)
  refine (mul_le_mul_of_nonneg_left (unfreeze hv (by norm_num : (0:ℝ) ≤ 51) dec) zp.le).trans ?_
  rw [mul_add,←mul_assoc _ _ (withinCost _ _),sub_eq_add_neg,exp_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (bound_Z hw hv α) (exp_pos _).le)
    (mul_le_mul_of_nonneg_right (tilted_chart hv reg l sc b hw α) (exp_pos _).le)

end Cubic
end Uniform
end HD44.Six
