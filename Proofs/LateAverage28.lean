import MixR28Average
/-! Integration of a regular conditional density approximation over offsets.
The integral only needs the uniform approximation on a growing ball. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology Matrix ContDiff
variable {p n s k : ℕ} {C D q M b ρ L κ K : ℝ}

theorem tail_factor28 (np : 0 < n) {z : ℝ} (zn : 0 ≤ z) (nz : (n:ℝ) ≤ z) (s : ℕ) :
    (1+z)^(3*s) ≤ (1+z)^(6*s) * stepSize n ^ (3*s) := by
  have np' : 0 < (n:ℝ) := by exact_mod_cast np
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have le : √(n:ℝ) ≤ 1+z := (Real.sqrt_le_iff.mpr ⟨np'.le,by nlinarith⟩).trans (by linarith)
  have one : 1 ≤ (1+z) * stepSize n := by
    rw [stepSize,← div_eq_mul_inv,le_div_iff₀ (sqrt_pos_of_pos np'),one_mul]
    exact le
  rw [show 6*s = 3*s+3*s by omega,pow_add,mul_assoc,← mul_pow]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ one)

theorem compact_average28 {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (np : 0 < n) (cn : 0 ≤ C) (dn : 0 ≤ D)
    (z : Y → ℝ) (zn : ∀ y, 0 ≤ z y) (zi : Integrable (fun y => (1+z y)^(6*s)) μ)
    (zm : (∫ y, (1+z y)^(6*s) ∂μ) ≤ M)
    (G F : Y → State p → ℝ)
    (mg : ∀ u, Measurable (fun y => G y u)) (bg : ∀ y u, |G y u| ≤ 1)
    (mf : Measurable (Function.uncurry F))
    (rf : ∀ y, Reg (3*s) (D*(1+z y)^(3*s)) (F y))
    (ap : ∀ u, ‖u‖ ≤ (s:ℝ) → ∀ y, z y ≤ (n:ℝ) → |G y u - F y u| ≤ C*stepSize n^(3*s)) :
    CompactApprox n s ((1+C+D)*M) (fun u => ∫ y, G y u ∂μ) := by
  let W := fun y => (1+z y)^(6*s)
  have w1 (y) : 1 ≤ W y := one_le_pow₀ (le_add_of_nonneg_right (zn _))
  have wn (y) : 0 ≤ W y := zero_le_one.trans (w1 y)
  have le (y) : (1+z y)^(3*s) ≤ W y :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (zn _)) (by omega)
  have a : 0 ≤ 1+C+D := by positivity
  have r (y) : Reg (3*s) ((1+C+D)*W y) (F y) := by
    apply (rf y).enlarge
    have h := zn y
    exact mul_le_mul (by linarith) (le y) (by positivity) a
  have gi (u : State p) : Integrable (fun y => G y u) μ :=
    (integrable_const (1:ℝ)).mono' (mg u).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact bg y u)
  have fi (u : State p) : Integrable (fun y => F y u) μ := by
    have me : Measurable (fun y => F y u) := mf.comp (measurable_id.prodMk measurable_const)
    exact (zi.const_mul (1+C+D)).mono' me.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact (r y).bound u)
  refine ⟨fun u => ∫ y, F y u ∂μ,?_,?_⟩
  · apply (Reg.average mf (zi.const_mul (1+C+D)) r).enlarge
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left zm a
  intro u hu
  let H := stepSize n ^ (3*s)
  have hn : 0 ≤ H := by unfold H stepSize; positivity
  have point (y) : |G y u - F y u| ≤ ((1+C+D)*H)*W y := by
    have yn := zn y
    rcases le_or_gt (z y) (n:ℝ) with h|h
    · apply (ap u hu y h).trans
      exact (mul_le_mul_of_nonneg_right (by linarith : C ≤ 1+C+D) hn).trans
        (le_mul_of_one_le_right (by positivity) (w1 y))
    have t : (1+z y)^(3*s) ≤ W y * H := tail_factor28 np yn h.le s
    calc
      _ ≤ 1 + D*(1+z y)^(3*s) := (abs_sub ..).trans (add_le_add (bg y u) ((rf y).bound u))
      _ ≤ (1+z y)^(3*s) + D*(1+z y)^(3*s) :=
        add_le_add (one_le_pow₀ (le_add_of_nonneg_right yn)) le_rfl
      _ = (1+D)*(1+z y)^(3*s) := by ring
      _ ≤ (1+C+D)*(W y*H) := mul_le_mul (by linarith) t (by positivity) a
      _ = _ := by ring
  rw [← integral_sub (gi u) (fi u)]
  apply abs_integral_le_integral_abs.trans
  have ig : Integrable (fun y => |G y u - F y u|) μ := ((gi u).sub (fi u)).abs
  refine (integral_mono ig (zi.const_mul ((1+C+D)*H)) point).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left zm (show 0 ≤ (1+C+D)*H by positivity)).trans_eq (by unfold H; ring)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.compact_average28
