import Mathlib.MeasureTheory.Integral.Bochner.Set
import SelfNormalized.Section832Mark
import SelfNormalized.Section832Mean
open Real Finset MeasureTheory
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve.Mark
variable {ι : Type*} [Fintype ι] {w : ι → ℝ}
variable {n : ℕ} {M D : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
set_option maxHeartbeats 1200000

def normalise (D : ℝ) (X : Ω → Fin n → ι → ℝ) (x : Ω) (i : Fin n) (j : ι) :=
  √(D/n)*|X x i j|

theorem energy_eq (dn : 0 ≤ D) (X : Ω → Fin n → ι → ℝ) (x : Ω) :
    energy D w (normalise D X x) = ∑ j, w j * fourth D X x j := by
  unfold energy moment
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold fourth
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold normalise
  rw [mul_pow,show (√(D/n))^4=(D/n)^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt (by positivity)],
    Even.pow_abs (by decide : Even 4)]
  ring

theorem energy_nn (dn : 0 ≤ D) (wn : ∀ j, 0 ≤ w j) (X : Ω → Fin n → ι → ℝ) (x : Ω) :
    0 ≤ energy D w (normalise D X x) := by
  classical
  rw [energy_eq dn]
  exact sum_nonneg fun j _ => mul_nonneg (wn j) (fourth_nn dn X x j)

/-- The inputs are marginal fourth moments of the entries. In particular
the coordinates may be dependent and the rows need not have identical laws. -/
theorem energy_mean [NeZero n] (dn : 0 ≤ D) (mn : 0 ≤ M)
    (wn : ∀ j, 0 ≤ w j) (mass : ∑ j, w j ≤ 1)
    (X : Ω → Fin n → ι → ℝ)
    (xi : ∀ i j, Integrable (fun x => (X x i j)^4) μ)
    (xm : ∀ i j, (∫ x, (X x i j)^4 ∂μ) ≤ M) :
    Integrable (fun x => energy D w (normalise D X x)) μ ∧
      (∫ x, energy D w (normalise D X x) ∂μ) ≤ M*(D^3/n) := by
  classical
  have i (j) := (fourth_mean dn X xi xm j).1.const_mul (w j)
  simp_rw [energy_eq dn]
  refine ⟨integrable_finset_sum _ (fun j _ => i j),?_⟩
  rw [integral_finset_sum _ (fun j _ => i j)]
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) mass)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (fourth_mean dn X xi xm j).2 (wn _)

theorem energy_tail [NeZero n] [IsProbabilityMeasure μ] (dn : 0 ≤ D) (mn : 0 ≤ M)
    (wn : ∀ j, 0 ≤ w j) (mass : ∑ j, w j ≤ 1)
    (X : Ω → Fin n → ι → ℝ)
    (xi : ∀ i j, Integrable (fun x => (X x i j)^4) μ)
    (xm : ∀ i j, (∫ x, (X x i j)^4 ∂μ) ≤ M) :
    μ.real {x | 1 < energy D w (normalise D X x)} ≤ M*(D^3/n) := by
  have h := energy_mean dn mn wn mass X xi xm
  let f := fun x => energy D w (normalise D X x)
  have i : Integrable f μ := h.1
  let g := i.aestronglyMeasurable.mk f
  have mg : Measurable g := i.aestronglyMeasurable.measurable_mk
  have eq : f =ᵐ[μ] g := i.aestronglyMeasurable.ae_eq_mk
  let T := {x | 1 < g x}
  have mt : MeasurableSet T := measurableSet_lt measurable_const mg
  have m : μ.real {x | 1 < f x} = μ.real T := by
    unfold Measure.real
    rw [measure_congr (show {x | 1 < f x} =ᵐ[μ] T from
      eq.mono fun x hx => by apply propext; change 1 < f x ↔ 1 < g x; rw [hx])]
  change μ.real {x | 1 < f x} ≤ _
  rw [m, ← integral_indicator_one mt]
  refine le_trans (integral_mono_ae ((integrable_const _).indicator mt) i ?_) h.2
  filter_upwards [eq] with x he
  by_cases u : x ∈ T
  · rw [Set.indicator_of_mem u, he]
    exact le_of_lt u
  rw [Set.indicator_of_not_mem u]
  exact energy_nn dn wn X x
#print axioms energy_tail
end OrdinaryWildThreeHalves.AdaptiveSieve.Mark
