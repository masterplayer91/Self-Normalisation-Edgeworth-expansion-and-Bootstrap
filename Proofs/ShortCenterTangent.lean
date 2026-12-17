import MixSplitLabels
import ShortCenterMoments
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ}

private theorem scalar_tangent (D : ℕ) {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : a+t ≤ b) :
    a^D + (a^D * D / a) * t ≤ b^D := by
  have d : -2 ≤ b/a-1 := by linarith [div_nonneg hb ha.le]
  have H := mul_le_mul_of_nonneg_left (one_add_mul_le_pow d D) (pow_nonneg ha.le D)
  rw [add_sub_cancel,← mul_pow,mul_div_cancel₀ _ ha.ne'] at H
  apply le_trans _ H
  have hn : 0 ≤ a^D * D / a := by positivity
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (show t ≤ b-a by linarith) hn))
  apply le_of_eq
  field_simp
  ring

theorem tangent_jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : ℕ) (x : Vec p) (f : Ω → Vec p)
    (h : ∀ j, Integrable (fun z => f z j) μ ∧ (∫ z, f z j ∂μ) = 0)
    (ig : Integrable (fun z => (1+‖x+f z‖)^D) μ) :
    (1+‖x‖)^D ≤ ∫ z, (1+‖x+f z‖)^D ∂μ := by
  by_cases x0 : ‖x‖ ≤ 0
  · have h0 : ‖x‖ = 0 := le_antisymm x0 (norm_nonneg _)
    rw [h0,add_zero,one_pow]
    have e := integral_mono (integrable_const (1:ℝ)) ig
      (fun z => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg (x+f z))))
    simpa using e
  obtain ⟨j,eq⟩ : ∃ j, ‖x j‖ = ‖x‖ := by
    by_contra! bad
    exact (lt_irrefl _) ((pi_norm_lt_iff (lt_of_not_ge x0)).mpr fun i =>
      lt_of_le_of_ne (norm_le_pi_norm x i) (bad i))
  rw [Real.norm_eq_abs] at eq
  let a := 1+‖x‖
  let c : ℝ := a^D * D / a
  let s : ℝ := if 0 ≤ x j then 1 else -1
  have lin (z : Ω) : a + s * f z j ≤ 1+‖x+f z‖ := by
    have norm : |x j + f z j| ≤ ‖x+f z‖ := norm_le_pi_norm (x+f z) j
    unfold s a
    split
    · rw [abs_of_nonneg (by assumption : 0 ≤ x j)] at eq
      linarith [(le_abs_self _).trans norm]
    · rw [abs_of_nonpos (le_of_not_ge (by assumption : ¬0 ≤ x j))] at eq
      linarith [(neg_le_abs _).trans norm]
  have point (z : Ω) : a^D + c*(s*f z j) ≤ (1+‖x+f z‖)^D :=
    scalar_tangent D (by unfold a;positivity) (by positivity) (lin z)
  have lower := integral_mono ((integrable_const _).add (((h j).1.const_mul s).const_mul c)) ig point
  simp only [Pi.add_apply] at lower
  rw [integral_add (integrable_const _) (((h j).1.const_mul s).const_mul c),
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,integral_const_mul,
    (h j).2,mul_zero,mul_zero,add_zero] at lower
  exact lower

theorem centered_coord (P : RowLaw p) {L : ℝ} (hl : 0 < L)
    (hd : (P:Measure (Vec p)).real (discard L) < 1) (n m : ℕ) (j : Fin p) :
    let Y := fun y : Rows m p => (inject n (Smooth.block (boundedLaw P L) n y)).1 j
    Integrable Y (goodRows P L m) ∧ (∫ y, Y y ∂goodRows P L m) = 0 := by
  intro Y
  let μ := boundedLaw P L
  letI : IsProbabilityMeasure μ := (keepWeight_facts P L hd).2.2.2.1
  let l := Fin.castAdd p j
  let g := fun x : Vec p => Smooth.lift x l
  have gi : Integrable g μ := by
    apply (integrable_const (L+L^2+1)).mono' ((measurable_pi_apply _).comp Smooth.lift_m).aestronglyMeasurable
    filter_upwards [Smooth.lift_ae P hl hd] with x hx
    exact hx l
  let F := fun x => stepSize n * (g x - ∫ y, g y ∂μ)
  have fi : Integrable F μ := (gi.sub (integrable_const _)).const_mul _
  have f0 : (∫ x, F x ∂μ) = 0 := by
    unfold F
    rw [integral_const_mul,integral_sub gi (integrable_const _),integral_const,
      measureReal_univ_eq_one,one_smul,sub_self,mul_zero]
  have row (i : Fin m) :
      Integrable (fun y => F (y i)) (goodRows P L m) ∧
      (∫ y, F (y i) ∂goodRows P L m) = 0 := by
    have mp : MeasurePreserving (fun x : Rows m p => x i) (goodRows P L m) μ :=
      row_eval (⟨μ,inferInstance⟩ : RowLaw p) i
    refine ⟨(mp.integrable_comp fi.aestronglyMeasurable).mpr fi,?_⟩
    have e := integral_map (μ:=goodRows P L m) mp.measurable.aemeasurable
      (show Measurable F by unfold F g; exact measurable_const.mul (((measurable_pi_apply l).comp Smooth.lift_m).sub_const _)).aestronglyMeasurable
    rw [mp.map_eq,f0] at e
    exact e.symm
  change Integrable (fun y => ∑ i, F (y i)) (goodRows P L m) ∧
    (∫ y, ∑ i, F (y i) ∂goodRows P L m) = 0
  refine ⟨integrable_finset_sum _ (fun i _ => (row i).1),?_⟩
  rw [integral_finset_sum _ (fun i _ => (row i).1)]
  exact sum_eq_zero fun i _ => (row i).2

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.tangent_jensen
#print axioms SelfNormalized.FixedEndpoint.Mixed.centered_coord
