import HD44.ChartExceptions
import HD44.TiltTensor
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

def lin (s z : ℝ) := s*core 4 z

theorem lin_cap (s z : ℝ) : |lin s z| ≤ |s| * 4 := by
  rw [lin,abs_mul]
  exact mul_le_mul_of_nonneg_left (cap_core (by norm_num) _) (abs_nonneg _)

theorem lin_bd (s : ℝ) : BD (lin s) :=
  ⟨measurable_const.mul (core_meas _), |s| * 4, by positivity, lin_cap s⟩

theorem centered_lin (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂) (s : ℝ) :
    (∫ z,lin s z ∂(ν:Measure ℝ)) = 0 := by
  have c := integral_congr_ae (support_id (law_bound hv))
  unfold lin
  rw [integral_const_mul,c,show (∫ w, id w ∂(ν:Measure ℝ)) = 0 from hw.mean,mul_zero]

theorem linear_mgf (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂) (s : ℝ) :
    Mill.Z (ν:Measure ℝ) (lin s) ≤ exp (16*s^2) := by
  let μ := (ν:Measure ℝ)
  have d := lin_bd s
  have i := d.ex.int μ
  rcases le_total (|s| * 4) 1 with sm|lg
  · have z (x : ℝ) : exp (lin s x) ≤ 1+lin s x+16*s^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (lin_cap s x) 2
      rw [sq_abs,mul_pow,sq_abs] at h
      linarith [exp_small ((lin_cap s x).trans sm)]
    have b : Integrable (fun z => 1+lin s z) μ := (integrable_const _).add (d.int μ)
    refine (integral_mono i (b.add (integrable_const (16*s^2))) z).trans ?_
    change (∫ z,1+lin s z+16*s^2 ∂μ) ≤ _
    rw [integral_add b (integrable_const _), integral_add (integrable_const _) (d.int μ),
      centered_lin hw hv]
    simp only [integral_const,measureReal_univ_eq_one,one_smul]
    linarith [add_one_le_exp (16*s^2)]
  · have e : |s| * 4 ≤ 16*s^2 := by nlinarith [sq_abs s]
    have b (z : ℝ) : exp (lin s z) ≤ exp (16*s^2) :=
      exp_le_exp.mpr ((le_abs_self _).trans ((lin_cap s z).trans e))
    exact (integral_mono i (integrable_const _) b).trans_eq (by simp)

def tiltScore (α : Vec n) := Mill.total (fun i => lin (α i))

theorem score_bd (α : Vec n) : BD (tiltScore α) := bd_total fun i => lin_bd (α i)

theorem bound_Z (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂) (α : Vec n) :
    Mill.Z (sample ν n) (tiltScore α) ≤ exp (16*∑ i,(α i)^2) := by
  rw [mul_sum]
  exact prod_mgf (rep n ν) (Y:=fun i => lin (α i)) (c:=fun i => 16*(α i)^2)
    fun i => linear_mgf hw hv _

theorem double_score (α w : Vec n) :
    tiltScore (fun i => 2*α i) w = 2*tiltScore α w := by
  simp [tiltScore,Mill.total,lin,mul_sum,mul_assoc]

theorem rows_eq_tilt (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂) (α : Vec n) :
    rows ν hw α = (sample ν n).tilted (tiltScore α) := by
  rw [show (sample ν n).tilted (tiltScore α) = _ from
       Osc.tilt_pi (rep n ν) (fun i => lin (α i)) (fun i => lin_bd _)]
  unfold rows indRows
  congr 1
  funext i
  change (ν:Measure ℝ).tilted (fun z => α i*z) = (ν:Measure ℝ).tilted (lin (α i))
  apply tilted_congr
  filter_upwards [support_id (law_bound hv)] with z e
  simp [lin,e]

end Cubic
end Uniform
end HD44.Six
