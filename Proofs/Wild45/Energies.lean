import Wild45.Recenter
import Wild45.Quadratic
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open Finset
structure Iso (ν : ProbabilityMeasure ℝ) : Prop where
  mean : (∫ z,z ∂(ν : Measure ℝ)) = 0
  si : Integrable (fun z => z^2) (ν:Measure ℝ)
  square : (∫ z,z^2 ∂(ν : Measure ℝ)) = 1
  fi : Integrable (fun z => z^4) (ν:Measure ℝ)

theorem Weight.iso (m : Weight ν) : Iso ν :=
  ⟨m.mean,m.int (by fun_prop),m.square,m.int (by fun_prop)⟩
def gaussianP : ProbabilityMeasure ℝ := ⟨N01,inferInstance⟩
theorem gaussian_iso : Iso gaussianP := by
  refine ⟨normal_mean,normal_i2,OrdinaryWildThreeHalves.Section811.gauss_sq_integral,?_⟩
  have h := gaussian_real_power (q:=((4:ℕ):ℝ)) (by norm_num)
  simp only [Real.rpow_natCast,Even.pow_abs (by decide : Even 4)] at h
  exact h

def fourthSum (a : Fin n → ℝ) := ∑ j,a j^4
def mixRow (a w : Fin n → ℝ) (j : Fin n) := a j * w j
variable {ι : Type} {l : Filter ι} {k : ι → ℕ}
abbrev draws (ν : ProbabilityMeasure ℝ) (k : ι → ℕ) := fun i => sample ν (k i)
variable (m : Iso ν) (a : ∀ i, Fin (k i) → ℝ)
  (hv : Tendsto (fun i => varianceSum (a i)) l (𝓝 1))
  (hf : Tendsto (fun i => fourthSum (a i)) l (𝓝 0))
  (hi : Tendsto (fun i => (k i:ℝ)⁻¹) l (𝓝 0))

include m hf hv in
theorem mixed_variance :
    Tendsto (fun z => varianceSum (mixRow (a z.1) z.2)) (chance l (draws ν k)) (𝓝 1) := by
  let f := fun i w => varianceSum (mixRow (a i) w) - varianceSum (a i)
  have h : Tendsto (fun z => f z.1 z.2) (chance l (draws ν k)) (𝓝 0) := by
    apply chance_squares _ f (fun i => fourthSum (a i)*(∫ z,z^4 ∂(ν:Measure ℝ)))
    · intro i
      have sq : Integrable (fun z => (z^2)^2) (ν:Measure ℝ) := by
        simpa only [←pow_mul] using m.fi
      have e := square_mean ν (fun j => (a i j)^2) (fun z => z^2) (by fun_prop) sq
      simpa only [f,mixRow,varianceSum,fourthSum,mul_pow,←pow_mul,m.square,mul_one] using e
    · simpa using hf.mul_const (∫ z,z^4 ∂(ν:Measure ℝ))
  have e := h.add (hv.comp (chance_fst l (draws ν k)))
  simpa only [f,Function.comp_def,sub_add_cancel,zero_add] using e

include m hf in
theorem mixed_four :
    Tendsto (fun z => fourthSum (mixRow (a z.1) z.2)) (chance l (draws ν k)) (𝓝 0) := by
  apply chance_small _ (fun i w => fourthSum (mixRow (a i) w))
    (fun i => fourthSum (a i)*(∫ z,z^4 ∂(ν:Measure ℝ)))
  · intro i
    have j (r:Fin (k i)) := projection_integral ν r (by fun_prop) m.fi
    have b (r:Fin (k i)) (_ : r ∈ univ) := (j r).1.const_mul (a i r ^ 4)
    simp only [fourthSum,mixRow,mul_pow,draws]
    refine ⟨integrable_finset_sum _ b,?_⟩
    rw [integral_finset_sum _ b,sum_mul]
    apply le_of_eq;apply sum_congr rfl;intro r _
    rw [integral_const_mul,(j r).2]
  · intro i w; exact sum_nonneg fun _ _ => by positivity
  · simpa using hf.mul_const (∫ z,z^4 ∂(ν:Measure ℝ))

include m hv hi in
theorem mixed_mean :
    Tendsto (fun z => dot (a z.1) z.2 * √((k z.1:ℝ)⁻¹)) (chance l (draws ν k)) (𝓝 0) := by
  apply chance_squares _ (fun i w => dot (a i) w * √((k i:ℝ)⁻¹))
    (fun i => varianceSum (a i)*(k i:ℝ)⁻¹)
  · intro i
    have b := square_mean ν (a i) (fun z => z) measurable_id m.si
    simp only [m.mean,m.square,mul_zero,sub_zero,mul_one] at b
    simp only [mul_pow,Real.sq_sqrt (show 0 ≤ (k i:ℝ)⁻¹ by positivity),draws]
    refine ⟨b.1.mul_const _,?_⟩
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right b.2 (by positivity)
  · simpa using hv.mul hi

end Wild45
