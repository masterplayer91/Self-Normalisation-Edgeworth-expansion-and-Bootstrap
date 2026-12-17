import SelfNormalized.Section824RunNormalized
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

variable {α c u : ℝ}

/-- The interpolation after subtracting the deterministic scatter.
The Gaussian arm has zero quadratic fluctuation. -/
def pathMeasure (ν : ProbabilityMeasure ℝ) (α : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal α • (ν : Measure ℝ).map (fun w => (w,w^2-1)) +
  ENNReal.ofReal (1-α) • (gaussianReal 0 1).map (fun w => (w,(0:ℝ)))

theorem path_prob (ν : ProbabilityMeasure ℝ) (ha : α ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (pathMeasure ν α) := by
  constructor
  rw [pathMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ha.1 (sub_nonneg.mpr ha.2), add_sub_cancel, ENNReal.ofReal_one]

def pathPhase (s t : ℝ) (x : ℝ × ℝ) := s*x.1 + t*x.2

theorem path_phi (ν : ProbabilityMeasure ℝ) (ha : α ∈ Icc (0:ℝ) 1) (s t : ℝ) :
    phi (pathMeasure ν α) (pathPhase s t) =
      (α:ℂ) * phi (ν:Measure ℝ) (quadPhase s t) + ((1-α:ℝ):ℂ) * exp (-s^2/2) := by
  let g := fun x => Complex.exp ((pathPhase s t x:ℂ)*Complex.I)
  have gm : Measurable g := by unfold g pathPhase; fun_prop
  have gi (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] : Integrable g μ :=
    (integrable_const (μ:=μ) (1:ℝ)).mono' gm.aestronglyMeasurable
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have gauss : (∫ w, g (w,0) ∂gaussianReal 0 1) = (exp (-s^2/2):ℂ) := by
    have eq : (∫ w, g (w,0) ∂gaussianReal 0 1) = charFun (gaussianReal 0 1) s := by
      rw [charFun_apply_real]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp [g,pathPhase,mul_comm]
    rw [eq,charFun_gaussianReal,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  change (∫ x, g x ∂pathMeasure ν α) = _
  rw [pathMeasure,integral_add_measure ((gi _).smul_measure ENNReal.ofReal_ne_top)
    ((gi _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2),
    integral_map (by fun_prop) gm.aestronglyMeasurable,
    integral_map (by fun_prop) gm.aestronglyMeasurable,gauss,
    Complex.real_smul,Complex.real_smul]
  rfl

private theorem exp_defect (cp : 0 < c) (un : 0 ≤ u) (uu : u ≤ 1) :
    exp (-c*u) ≤ 1-c/(1+c)*u := by
  rw [neg_mul, exp_neg]
  have cmp : 1+c*u ≤ exp (c*u) := by linarith only [add_one_le_exp (c*u)]
  refine (one_div_le_one_div_of_le (by positivity) cmp |>.trans' (one_div _).symm.le).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have a : c/(1+c)*u*(1+c*u) ≤ c*u := by
    refine (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_of_le_one_right cp.le uu))
      (show 0 ≤ c/(1+c)*u by positivity)).trans_eq ?_
    field_simp
  linarith only [a]

/-- In the first half of the path only the linear slot is required.
In the second half the multiplier component supplies both directions. -/
def activeSlot (α t : ℝ) := if 1/2 ≤ α then t else 0

theorem path_row_damping :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ProbabilityMeasure ℝ, ν = runOneLaw ∨ ν = runTwoLaw →
      ∀ α ∈ Icc (0:ℝ) 1, ∀ s t : ℝ,
        ‖phi (pathMeasure ν α) (pathPhase s t)‖ ≤
          exp (-c * min 1 (s^2+(activeSlot α t)^2)) := by
  obtain ⟨C,Cp,damp⟩ := both_runs_damping
  let a := min C (1/2)
  have ap : 0 < a := by unfold a; positivity
  let k := a/(1+a)
  have kp : 0 < k := by unfold k; positivity
  refine ⟨k/2,by positivity,?_⟩
  intro ν law α ha s t
  have bn := sub_nonneg.mpr ha.2
  rw [path_phi ν ha]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,quadPhase_norm,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha.1,abs_of_nonneg bn,abs_of_pos (exp_pos _)]
  have m := mul_le_mul_of_nonneg_left (damp ν law s t) ha.1
  refine (add_le_add m le_rfl).trans (le_trans ?_ (add_one_le_exp _))
  have cast : a ≤ C := min_le_left _ _
  have ah : a ≤ 1/2 := min_le_right _ _
  have w : 0 ≤ min 1 (s^2+t^2) := by positivity
  have w0 : exp (-C * min 1 (s^2+t^2)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) w)
  by_cases h : 1/2 ≤ α
  · rw [activeSlot, if_pos h]
    have w1 : exp (-C * min 1 (s^2+t^2)) ≤ 1-k*min 1 (s^2+t^2) :=
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg cast) w)).trans
        (exp_defect ap w (min_le_left _ _))
    have g : exp (-s^2/2) ≤ 1 := exp_le_one_iff.mpr (by linarith [sq_nonneg s])
    linarith only [mul_le_mul_of_nonneg_left w1 ha.1, mul_le_mul_of_nonneg_left g bn,
      mul_le_mul_of_nonneg_right h (mul_nonneg kp.le w)]
  · rw [activeSlot, if_neg h,zero_pow (by decide : 2 ≠ 0),add_zero]
    have v : 0 ≤ min 1 (s^2) := by positivity
    have g : exp (-s^2/2) ≤ 1-k*min 1 (s^2) := by
      refine le_trans (exp_le_exp.mpr ?_) (exp_defect ap v (min_le_left _ _))
      linarith only [mul_le_mul ah (min_le_right 1 (s^2)) v (by norm_num)]
    have m : 1/2 ≤ 1-α := by linarith
    linarith only [mul_le_mul_of_nonneg_left w0 ha.1, mul_le_mul_of_nonneg_left g bn,
      mul_le_mul_of_nonneg_right m (mul_nonneg kp.le v)]

end SelfNormalized.TwoRunBounds
end
