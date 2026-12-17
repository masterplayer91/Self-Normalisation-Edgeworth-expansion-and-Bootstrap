import EndpointPath
import EndpointPrefix
/-! The first initial difference is a one-row Taylor problem. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory Finset
open scoped BigOperators

def rowCurve {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (x : Vec p) (t : ℝ) : ℝ :=
  let z := t / √(1-t^2)
  gaussianBoundary A B (Sum.elim (fun l => z * x l) (fun l => (z * x l)^2))

private theorem single_scale {n : ℕ} (hn : 1 < n) :
    stepSize n / √(1-(stepSize n)^2) = (√((n-1:ℕ):ℝ))⁻¹ := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have sq : ((n-1:ℕ):ℝ) = (n:ℝ)*(1-(stepSize n)^2) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, stepSize, inv_pow, sq_sqrt np.le]
    field_simp
  rw [sq, sqrt_mul np.le, mul_inv, div_eq_mul_inv]
  rfl

theorem shifts_one {p n : ℕ} (hn : 1 < n) (x : Rows n p) :
    let i : Fin n := ⟨0,by omega⟩
    let z := stepSize n / √(1-(stepSize n)^2)
    shifts 1 x = Sum.elim (fun l => z * x i l) (fun l => (z * x i l)^2) := by
  intro i z
  have e (j : Fin n) : j.val < 1 ↔ j = i := by
    change j.val < 1 ↔ j = ⟨0,_⟩
    rw [Fin.ext_iff]; simp
  have ze : z = (√((n-1:ℕ):ℝ))⁻¹ := single_scale hn
  funext l
  cases l with
  | inl l => simp [shifts, e, ze, div_eq_mul_inv, mul_comm]
  | inr l =>
    simp [shifts, e, ze, mul_pow, inv_pow, sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv, mul_comm]

theorem stage_one_integral {p n : ℕ} (hn : 1 < n) (P : RowLaw p)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (hm : Measurable (fun x => rowCurve A B x (stepSize n))) :
    actual P A B n 1 =
      ∫ x, rowCurve A B (cutVec (√(n:ℝ)) x) (stepSize n) ∂(P : Measure (Vec p)) := by
  let U := clippedLaw P (√(n:ℝ))
  let i : Fin n := ⟨0,by omega⟩
  let f := fun x => rowCurve A B x (stepSize n)
  have cutm : Measurable (cutVec (p:=p) (√(n:ℝ))) := by
    apply measurable_pi_lambda; intro j
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp (measurable_pi_apply j)
  have e1 : (∫ x : Rows n p, f (x i) ∂(Measure.pi fun _ : Fin n => (U : Measure (Vec p)))) =
      ∫ y, f y ∂(U : Measure (Vec p)) := by
    have e := row_eval U i
    conv_rhs => rw [← e.map_eq, integral_map e.measurable.aemeasurable hm.aestronglyMeasurable]
  rw [prefix_identity hn]
  unfold gaussianPrefix
  simp_rw [shifts_one hn]
  refine e1.trans ?_
  change (∫ y, f y ∂(P : Measure (Vec p)).map (cutVec (√(n:ℝ)))) = _
  rw [integral_map cutm.aemeasurable hm.aestronglyMeasurable]

def onePolynomial {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (s n : ℕ) : ℝ :=
  ∫ x, ∑ r ∈ range (s+1+1), stepSize n ^ r * pathCoeff (rowCurve A B) n r x
    ∂(P : Measure (Vec p))

/-- The probabilistic error at the first initial node. The remaining Gaussian
calculation is to bound the derivatives and match the resulting finite
polynomial to the cumulant expression. -/
theorem first_initial_taylor {p s n : ℕ} {δ K M : ℝ} (hn : 1 < n)
    (dp : 0 < δ) (d1 : δ ≤ 1) (kn : 0 ≤ K)
    (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (mom : momentBound P (s+1+δ) M)
    (bounds : PathBounds (rowCurve A B) n (s+1) K) :
    (n:ℝ) * |fd (actual P A B n) 1 0 - (onePolynomial P A B s n - gaussianBoundary A B 0)| ≤
      ((1+2*((s+2:ℕ):ℝ))*K*(1+p*M)) / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  have np : 0 < n := by omega
  let f := fun x => rowCurve A B (cutVec (√(n:ℝ)) x) (stepSize n)
  let g := fun x => ∑ r ∈ range (s+1+1), stepSize n ^ r * pathCoeff (rowCurve A B) n r x
  have cutm : Measurable (cutVec (p:=p) (√(n:ℝ))) := by
    apply measurable_pi_lambda; intro j
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp (measurable_pi_apply j)
  have fi : Integrable f (P : Measure (Vec p)) := by
    apply (integrable_const (1:ℝ)).mono' (bounds.measurable.comp cutm).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖f x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x from ENNReal.toReal_nonneg)]
    exact measureReal_le_one
  have ri : Integrable (fun x => f x - g x) (P : Measure (Vec p)) :=
    (path_remainder np (by push_cast; linarith : ((s+1:ℕ):ℝ) ≤ (s:ℝ)+1+δ)
      (by push_cast; linarith) kn P mom _ bounds).1
  have gi : Integrable g (P : Measure (Vec p)) := by
    have h := fi.sub ri
    simpa [Pi.sub_def] using h
  have e : actual P A B n 0 = gaussianBoundary A B 0 := stage_zero np _ _ _
  rw [fd, fd, fd, zero_add, e, sub_sub_sub_cancel_right, stage_one_integral hn _ _ _ bounds.measurable]
  change (n:ℝ) * |(∫ x, f x ∂(P : Measure (Vec p))) - ∫ x, g x ∂(P : Measure (Vec p))| ≤ _
  rw [← integral_sub fi gi]
  exact endpoint_path np dp d1 kn P mom _ bounds
end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.first_initial_taylor
