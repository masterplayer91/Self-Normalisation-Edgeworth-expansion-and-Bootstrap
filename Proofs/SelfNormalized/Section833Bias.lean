import Mathlib.MeasureTheory.Integral.Bochner.Set
import SelfNormalized.Section833Mark
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable [IsProbabilityMeasure μ] {Q C U : α → ℝ}

theorem HasScore.parent {f : α → ℝ}
    (h : HasScore μ (center μ f) K) : Integrable f μ := by
  have e : f = fun x => center μ f x + ∫ y, f y ∂μ := by
    funext x
    simp [center]
  rw [e]
  exact (show Integrable (fun x => center μ f x + ∫ y, f y ∂μ) μ from
    h.int.add (integrable_const _))

namespace Model

theorem bias (h : Model μ Q C U K) (d : ℝ) :
    Integrable (original Q C d) μ ∧
    |(∫ x, original Q C d x ∂μ) - (∫ x, approx Q C U d x ∂μ)| ≤ d^2*K := by
  let g := fun x => original Q C d x - approx Q C U d x
  have gm : Measurable g := (h.qm.add (measurable_const.mul h.cm)).sub (h.approx_meas d)
  have a (x : α) : |g x| ≤ d^2*U x := (h.dom x).remove d
  have b := h.ui.const_mul (d^2)
  have i : Integrable g μ := by
    refine b.mono' gm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact a x
  have j := (h.score d).parent
  have k : Integrable (original Q C d) μ := by
    have eq : (fun x => g x + approx Q C U d x) = original Q C d := by
      funext x
      simp [g]
    rw [←eq]
    exact i.add j
  refine ⟨k,?_⟩
  rw [←integral_sub k j]
  refine (abs_integral_le_integral_abs).trans ((integral_mono i.abs b a).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.avg (sq_nonneg d)

theorem exceptional (h : Model μ Q C U K) (d : ℝ) :
    μ.real {x | 1 < d^4*U x} ≤ d^4*K := by
  let E := {x | 1 < d^4*U x}
  have m : MeasurableSet E := measurableSet_lt measurable_const (measurable_const.mul h.um)
  have i := h.ui.const_mul (d^4)
  have a (x) : E.indicator (1 : α → ℝ) x ≤ d^4 * U x := by
    by_cases u : x ∈ E
    · rw [Set.indicator_of_mem u]; exact le_of_lt u
    rw [Set.indicator_of_not_mem u]
    exact mul_nonneg (by positivity) (h.dom x).nonneg
  rw [←integral_indicator_one m]
  refine (integral_mono ((integrable_const _).indicator m) i a).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.avg (by positivity)

end Model

def bad (n : ℕ) (d : ℝ) (U : α → ℝ) :=
  {x : Fin n → α | ∃ i, 1 < d^4 * U (x i)}

theorem eval_mass (μ : Measure α) [IsProbabilityMeasure μ] (i : Fin n) (s : Set α) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | x i ∈ s} = μ.real s := by
  let A := fun j : Fin n => if j=i then s else Set.univ
  have eq : {x : Fin n → α | x i ∈ s} = Set.univ.pi A := by
    ext x
    constructor
    · intro h j _
      by_cases ji : j=i
      · simpa [A,ji] using (show x i ∈ s from h)
      simp [A,ji]
    intro h
    simpa [A] using h i (Set.mem_univ _)
  rw [eq]
  unfold Measure.real
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ j, μ.real (A j)) = μ.real s
  have e (j) : μ.real (A j) = if j=i then μ.real s else 1 := by
    unfold A
    split_ifs <;> simp
  simp_rw [e]
  simp

theorem Model.bad_sample (h : Model μ Q C U K) (n : ℕ) (d : ℝ) :
    (Measure.pi (fun _ : Fin n => μ)).real (bad n d U) ≤ n*(d^4*K) := by
  let A := fun i : Fin n => {x : Fin n → α | 1 < d^4 * U (x i)}
  have e : bad n d U = ⋃ i, A i := by ext; simp [A,bad]
  rw [e]
  refine (measureReal_iUnion_fintype_le A).trans ?_
  have a (i) : (Measure.pi (fun _ : Fin n => μ)).real (A i) ≤ d^4*K :=
    (eval_mass μ i {x | 1 < d^4*U x}).le.trans (h.exceptional d)
  exact (sum_le_sum (s:=univ) fun i _ => a i).trans_eq (by simp)
#print axioms Model.bad_sample

end OrdinaryWildThreeHalves.Calibration
