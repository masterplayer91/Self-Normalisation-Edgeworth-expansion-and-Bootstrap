import Wild45.Refresh
import Wild45.Smooth
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

theorem intΦ {f : E → ℝ} (m : Measurable f) : Integrable (fun z => Φ (f z)) μ := by
  apply Integrable.mono' (integrable_const (1:ℝ)) (phi_cont.measurable.comp m).aestronglyMeasurable
  exact ae_of_all _ fun z => by rw [Function.comp_apply,Real.norm_of_nonneg (phi01 _).1];exact (phi01 _).2

theorem iidΦ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (mi : Integrable (fun z => z) μ) (si : Integrable (fun z => z^2) μ)
    (ti : Integrable (fun z => |z|^3) μ) (e : (∫ z,z ∂μ)=0) (s : (∫ z,z^2 ∂μ)=1)
    (x a : ℝ) :
    |(∫ z, Φ (x+a*z) ∂μ) - (Φ x + (-x*pdf x)*a^2/2)| ≤
      Lφ*(∫ z, |z|^3 ∂μ)*|a|^3 := by
  let f := fun z => Φ (x+a*z) - Φ x - (pdf x*a)*z - ((-x*pdf x)*a^2/2)*z^2
  have i : Integrable (fun z => Φ (x+a*z)) μ := intΦ (by fun_prop)
  have j : Integrable (fun z => Φ (x+a*z)-Φ x) μ := i.sub (integrable_const _)
  have k : Integrable (fun z => Φ (x+a*z)-Φ x-(pdf x*a)*z) μ := j.sub (mi.const_mul _)
  have fi : Integrable f μ := k.sub (si.const_mul _)
  have h : (∫ z, f z ∂μ) = (∫ z, Φ (x+a*z) ∂μ) - (Φ x + (-x*pdf x)*a^2/2) := by
    unfold f
    rw [integral_sub k (si.const_mul _), integral_sub j (mi.const_mul _),
      integral_sub i (integrable_const _), integral_const_mul, integral_const_mul,e,s]
    simp;ring
  rw [←h]
  refine abs_integral_le_integral_abs.trans ?_
  apply (integral_mono fi.abs (ti.const_mul (Lφ*|a|^3)) ?_).trans
  · rw [integral_const_mul];exact le_of_eq (by ring)
  intro z
  have r := normal_bound x (a*z)
  rw [abs_mul,mul_pow] at r
  unfold f
  convert r using 1 <;> ring

def factor (ν : ProbabilityMeasure ℝ) :=
  Lφ*((∫ w, |w|^3 ∂(ν:Measure ℝ)) + ∫ w, |w|^3 ∂N01)

theorem normal_i3 : Integrable (fun z => |z|^3) N01 := by
  have h := gaussian_real_power (q:=((3:ℕ):ℝ)) (by norm_num)
  simp only [Real.rpow_natCast] at h
  exact h
theorem replace1 (m : Weight ν) (x a : ℝ) :
    |(∫ w, Φ (x+a*w) ∂(ν:Measure ℝ)) - (∫ z, Φ (x+a*z) ∂N01)| ≤ factor ν * |a|^3 := by
  have p := iidΦ (ν:Measure ℝ) (m.int continuous_id) (m.int (by fun_prop)) (m.int (by fun_prop))
    m.mean m.square x a
  have d := iidΦ N01 normal_i normal_i2 normal_i3 normal_mean
    OrdinaryWildThreeHalves.Section811.gauss_sq_integral x a
  unfold factor
  exact abs_le.mpr ⟨by linarith [(abs_le.mp p).1,(abs_le.mp d).2],
    by linarith [(abs_le.mp p).2,(abs_le.mp d).1]⟩

theorem bound_int {f g : E → ℝ} (i : Integrable f μ) (j : Integrable g μ)
    (e : ∀ x, |f x-g x| ≤ b) :
    |(∫ x,f x ∂μ) - (∫ x,g x ∂μ)| ≤ b := by
  rw [←integral_sub i j]
  apply abs_integral_le_integral_abs.trans
  simpa using integral_mono (i.sub j).abs (integrable_const b) e

end Wild45
