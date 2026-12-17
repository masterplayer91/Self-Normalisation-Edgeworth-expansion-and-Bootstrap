import EndpointGoodRows
/-! Removing the rare labels without conditioning any of the switched rows.
The indicator in retainedStage depends only on the first i ORIGINAL rows
and is held fixed throughout the s-fold difference at i. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators

def cutArray {n p : ℕ} (x : Rows n p) : Rows n p := fun k => cutVec (√(n:ℝ)) (x k)

def safeKernel {p n : ℕ} (d : ℝ → ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (j : ℕ) (x : Rows n p) :=
  (Measure.pi (fun _ : Fin p => gaussianReal 0 1)).real {z | safeHybrid d A j x z ∈ B}

def retainedStage {p : ℕ} (d : ℝ → ℝ) (L : ℝ) (P : RowLaw p)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) (n i j : ℕ) :=
  ∫ x : Rows n p in (manyBad L i)ᶜ, safeKernel d A B j (cutArray x) ∂(rawSample P n)

theorem safeKernel_meas {n p : ℕ} {d : ℝ → ℝ} (md : Measurable d)
    (A : Matrix (Fin p) (Fin p) ℝ) {B : Set (Vec p)} (rect : isRectangle B) (j : ℕ) :
    Measurable (safeKernel (n:=n) d A B j) := by
  have mb : MeasurableSet B := by
    obtain ⟨I,h,rfl⟩ := rect
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun k => (measurable_pi_apply _) (h k).measurableSet
  have mh : Measurable (Function.uncurry (safeHybrid (n:=n) d A j)) := by
    apply measurable_pi_lambda; intro k
    apply Measurable.div
    · apply Measurable.add
      · apply Finset.measurable_sum; intro l _
        by_cases h : l.val < j <;> simp only [h, if_true, if_false, not_false_eq_true] <;> fun_prop
      · fun_prop
    · exact measurable_const.mul (md.comp (((energy_measurable j k).comp measurable_fst).div_const _))
  exact (measurable_measure_prodMk_left (ν:=Measure.pi (fun _ : Fin p => gaussianReal 0 1))
    (mh mb)).ennreal_toReal

theorem retain_error {n p : ℕ} {d : ℝ → ℝ} (md : Measurable d)
    (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) {B : Set (Vec p)} (rect : isRectangle B)
    (L : ℝ) (mass : (P : Measure (Vec p)).real (discard L) ≤ 1/32) (i j : ℕ) :
    |safeActual d P A B n j - retainedStage d L P A B n i j| ≤ exp (-(1/16:ℝ)*n) := by
  have cutm : Measurable (cutVec (p:=p) (√(n:ℝ))) := by
    apply measurable_pi_lambda; intro k
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp (measurable_pi_apply k)
  have law : MeasurePreserving cutArray (rawSample P n) (samples P n) := by
    apply measurePreserving_pi; intro k
    exact ⟨cutm,rfl⟩
  let F := safeKernel (n:=n) d A B j
  let f := F ∘ cutArray
  let S := manyBad (n:=n) (p:=p) L i
  let μ := rawSample P n
  have sm : MeasurableSet S := manyBad_meas _ _
  have fm : Measurable F := safeKernel_meas md A rect j
  have bound (x : Rows n p) : |f x| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ f x from measureReal_nonneg)]
    exact measureReal_le_one
  have fi : Integrable f μ := (integrable_const (1:ℝ)).mono'
    (fm.comp law.measurable).aestronglyMeasurable (ae_of_all _ bound)
  have all_eq : safeActual d P A B n j = ∫ x, f x ∂μ := by
    change (∫ x, F x ∂(samples P n)) = _
    rw [←law.map_eq, integral_map law.measurable.aemeasurable fm.aestronglyMeasurable]
    rfl
  change |safeActual d P A B n j - (∫ x in Sᶜ, f x ∂μ)| ≤ _
  rw [all_eq, ← integral_add_compl sm fi, add_sub_cancel_right]
  apply abs_integral_le_integral_abs.trans
  have le := integral_mono fi.integrableOn.abs
    (integrable_const (μ:=μ.restrict S) (1:ℝ)) bound
  rw [setIntegral_const,smul_eq_mul,mul_one] at le
  exact le.trans (manyBad_bound P L mass i)

def RetainedEstimate (d : ℝ → ℝ) (L : ℝ) (p s : ℕ) (q M κ K b ρ : ℝ) : Prop :=
  RowsEstimate p s q M κ K b ρ (fun P A B n C =>
    ∀ i : ℕ, i+s ≤ n → |fd (retainedStage d L P A B n i) s i| ≤ C * (stepSize n)^(3*s))

theorem safe_of_retained {p s : ℕ} {q M κ K b ρ : ℝ} (q0 : 0 < q)
    {d : ℝ → ℝ} (md : Measurable d)
    (hr : ∀ᶠ L : ℝ in atTop, RetainedEstimate d L p s q M κ K b ρ) :
    SafeMixedEstimate d p s q M κ K b ρ := by
  obtain ⟨L,est,_,mass⟩ := (hr.and
    (discard_small p (M:=M) q0 (by norm_num : (7/8:ℝ) < 1))).exists
  obtain ⟨C,c0,ev⟩ := est
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [ev, decay_budget s 1 (by norm_num : (0:ℝ) < 1/16)] with n hn small
  intro n2 P A std mom sp fac gap B rect i hi
  have prob : (P : Measure (Vec p)).real (discard L) ≤ 1/32 := by
    apply (mass P mom).trans; norm_num
  have err := difference_lipschitz (retain_error (n:=n) md P A rect L prob i) s i
  simp only [Nat.cast_one,one_mul] at small
  have mix := hn n2 P A std mom sp fac gap B rect i hi
  have tr := abs_sub_le (fd (safeActual d P A B n) s i) (fd (retainedStage d L P A B n i) s i) 0
  rw [sub_zero,sub_zero] at tr
  exact tr.trans ((add_le_add (err.trans small) mix).trans_eq (by ring))

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.safe_of_retained
