import SelfNormalized.Section833Bounds
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


/-- One index per triple, allowing repetitions and sparse or dense tensors.
Use zero coefficients in either form when needed. -/
structure Forms (ι α : Type*) [Fintype ι] where
  a : ι → ℝ
  b : ι → ℝ
  x : ι → α → ℝ
  y : ι → α → ℝ
  z : ι → α → ℝ
  am : mass a ≤ 1
  bm : mass b ≤ 1

namespace Forms
variable (F : Forms ι α)

def quad (v : α) := applySum F.a (fun j => F.x j v * F.y j v)
def cube (v : α) := applySum F.b (fun j => F.x j v * F.y j v * F.z j v)
def envelope (v : α) :=
  ∑ j, (|F.a j| + |F.b j|)*(F.x j v ^ 4 + F.y j v ^ 4 + F.z j v ^ 4)

omit [MeasurableSpace α] in
theorem bounded (v : α) : Bound (F.quad v) (F.cube v) (F.envelope v) := by
  let m (j : ι) := max (max |F.x j v| |F.y j v|) |F.z j v|
  have l (j) : |F.x j v| ≤ m j := (le_max_left ..).trans (le_max_left ..)
  have r (j) : |F.y j v| ≤ m j := (le_max_right ..).trans (le_max_left ..)
  have t (j) : |F.z j v| ≤ m j := le_max_right ..
  have mn (j) : 0 ≤ m j := (abs_nonneg _).trans (t j)
  have q (j) : |F.x j v * F.y j v| ≤ (m j)^2 := by
    rw [abs_mul,sq]; exact mul_le_mul (l j) (r j) (abs_nonneg _) (mn j)
  have c (j) : |F.x j v * F.y j v * F.z j v| ≤ (m j)^3 := by
    rw [abs_mul,show (3:ℕ)=2+1 by decide,pow_succ]
    exact mul_le_mul (q j) (t j) (abs_nonneg _) (sq_nonneg _)
  have h (j) : (m j)^4 ≤ F.x j v ^ 4 + F.y j v ^ 4 + F.z j v ^ 4 := by
    unfold m
    rcases max_choice (max |F.x j v| |F.y j v|) |F.z j v| with e|e
    · rw [e]
      rcases max_choice |F.x j v| |F.y j v| with g|g <;>
        rw [g,Even.pow_abs (by decide : Even (4:ℕ))] <;>
        linarith only [show 0 ≤ F.x j v ^ 4 by positivity,
          show 0 ≤ F.y j v ^ 4 by positivity,show 0 ≤ F.z j v ^ 4 by positivity]
    rw [e,Even.pow_abs (by decide : Even (4:ℕ))]
    exact le_add_of_nonneg_left (by positivity)
  have f (a : ι → ℝ) (u : ∀ j, |a j| ≤ |F.a j| + |F.b j|) :
      fourthMass a m ≤ F.envelope v :=
    sum_le_sum fun j _ => mul_le_mul (u j) (h j) (by positivity) (by positivity)
  have a := (quadratic_bound F.a m _ F.am q).trans
    (f F.a (fun _ => le_add_of_nonneg_right (abs_nonneg _)))
  have b := f F.b (fun _ => le_add_of_nonneg_left (abs_nonneg _))
  exact ⟨(sq_nonneg _).trans a, a, (cubic_bound F.b m _ F.bm c).trans
    (pow_le_pow_left₀ (fourth_nn _ _) b 3)⟩

structure Marginal (μ : Measure α) (M : ℝ) : Prop where
  mx : ∀ i, Measurable (F.x i)
  my : ∀ i, Measurable (F.y i)
  mz : ∀ i, Measurable (F.z i)
  ix : ∀ i, Integrable (fun v => F.x i v ^ 4) μ
  iy : ∀ i, Integrable (fun v => F.y i v ^ 4) μ
  iz : ∀ i, Integrable (fun v => F.z i v ^ 4) μ
  bx : ∀ i, (∫ v, F.x i v ^ 4 ∂μ) ≤ M
  by₀ : ∀ i, (∫ v, F.y i v ^ 4 ∂μ) ≤ M
  bz : ∀ i, (∫ v, F.z i v ^ 4 ∂μ) ≤ M

theorem average (h : F.Marginal μ M) (mn : 0 ≤ M) :
    Integrable F.envelope μ ∧ (∫ v, F.envelope v ∂μ) ≤ 6*M := by
  let g (i : ι) (v : α) := (|F.a i| + |F.b i|)*(F.x i v ^ 4 + F.y i v ^ 4 + F.z i v ^ 4)
  have gi (i) : Integrable (g i) μ :=
    (((h.ix i).add (h.iy i)).add (h.iz i)).const_mul _
  refine ⟨integrable_finset_sum _ (fun i _ => gi i),?_⟩
  change (∫ v, ∑ i, g i v ∂μ) ≤ _
  rw [integral_finset_sum _ (fun i _ => gi i)]
  refine le_trans (b:=∑ i, (|F.a i| + |F.b i|)*(3*M)) (sum_le_sum fun i _ => ?_) ?_
  · unfold g
    have xy : Integrable (fun v => F.x i v ^ 4 + F.y i v ^ 4) μ := (h.ix i).add (h.iy i)
    rw [integral_const_mul,integral_add xy (h.iz i),
      integral_add (h.ix i) (h.iy i)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h.bx i,h.by₀ i,h.bz i]
  rw [←sum_mul,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_right (add_le_add F.am F.bm)
    (show 0 ≤ 3*M by positivity)).trans_eq (by ring)

#print axioms average
end Forms

end OrdinaryWildThreeHalves.Calibration
