import EndpointPrefix

/-! Uniform bounded-component extraction and damping for the lifted row.
Condition on a fixed cube, chosen before the sample size. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments CutProjection MeasureTheory Real Filter Set Cramer OperatorCylinder
open scoped BigOperators ENNReal

def discard {p : ℕ} (L : ℝ) : Set (Vec p) :=
  ⋃ j ∈ (Finset.univ : Finset (Fin p)), {x : Vec p | L < |x j|}

theorem discard_meas (p : ℕ) (L : ℝ) : MeasurableSet (discard (p:=p) L) := by
  apply MeasurableSet.iUnion; intro j
  apply MeasurableSet.iUnion; intro _
  exact measurableSet_lt measurable_const (measurable_pi_apply j).abs

theorem discard_small (p : ℕ) {q M ρ : ℝ} (hq : 0 < q) (hr : ρ < 1) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ ∀ P : RowLaw p, momentBound P q M →
      (P : Measure (Vec p)).real (discard L) ≤ (1-ρ)/4 := by
  have pos : 0 < (1-ρ)/4 := by linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop hq).eventually_ge_atTop ((p:ℝ)*M/((1-ρ)/4))] with L hL h
  refine ⟨hL,?_⟩
  intro P mom
  apply (projection_deletion P Finset.univ mom hq.le hL).trans
  rw [Finset.card_univ, Fintype.card_fin, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [mul_comm ((1-ρ)/4)]
  exact (div_le_iff₀ pos).mp h

def keepWeight {p : ℕ} (P : RowLaw p) (L : ℝ) : Vec p → ℝ :=
  (discard L)ᶜ.indicator (fun _ => ((P : Measure (Vec p)).real (discard L)ᶜ)⁻¹)

def boundedLaw {p : ℕ} (P : RowLaw p) (L : ℝ) : Measure (Vec p) :=
  (P : Measure (Vec p)).withDensity (fun x => ENNReal.ofReal (keepWeight P L x))

theorem keepWeight_facts {p : ℕ} (P : RowLaw p) (L : ℝ)
    (h : (P : Measure (Vec p)).real (discard L) < 1) :
    let μ := (P : Measure (Vec p))
    Measurable (keepWeight P L) ∧ Integrable (keepWeight P L) μ ∧
    (∀ x, 0 ≤ keepWeight P L x) ∧ IsProbabilityMeasure (boundedLaw P L) ∧
    (∫ x, |keepWeight P L x - 1| ∂μ) = 2*μ.real (discard L) := by
  intro μ
  let S := discard (p:=p) L
  let a := μ.real Sᶜ
  have sm : MeasurableSet S := discard_meas p L
  have eq : a = 1 - μ.real S := by
    dsimp [a]; rw [measureReal_compl sm, measureReal_univ_eq_one]
  have ap : 0 < a := eq.symm ▸ sub_pos.mpr h
  have a1 : a ≤ 1 := measureReal_le_one
  have wm : Measurable (keepWeight P L) := measurable_const.indicator sm.compl
  have wi : Integrable (keepWeight P L) μ := (integrable_const _).indicator sm.compl
  have wp : ∀ x, 0 ≤ keepWeight P L x := fun x =>
    Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr ap.le) _
  have integral : (∫ x, keepWeight P L x ∂μ) = 1 := by
    change (∫ x, Sᶜ.indicator (fun _ => a⁻¹) x ∂μ) = _
    rw [integral_indicator sm.compl, setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀ ap.ne'
  refine ⟨wm,wi,wp,?_,?_⟩
  · constructor
    change (μ.withDensity (fun x => ENNReal.ofReal (keepWeight P L x))) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal wi (ae_of_all _ wp), integral, ENNReal.ofReal_one]
  have ident : (fun x => |keepWeight P L x - 1|) =
      fun x => (keepWeight P L x - 1) + S.indicator (fun _ => (2:ℝ)) x := by
    funext x
    by_cases hx : x ∈ S
    · have w0 : keepWeight P L x = 0 := indicator_of_not_mem (show x ∉ Sᶜ from fun h => h hx) _
      rw [w0, indicator_of_mem hx]; norm_num
    · have w1 : keepWeight P L x = a⁻¹ := indicator_of_mem (mem_compl hx) _
      rw [w1, indicator_of_not_mem hx, add_zero, abs_of_nonneg]
      exact sub_nonneg.mpr ((one_le_inv₀ ap).mpr a1)
  have iss : Integrable (fun x => keepWeight P L x - 1) μ := wi.sub (integrable_const (1:ℝ))
  rw [ident, integral_add iss ((integrable_const (2:ℝ)).indicator sm),
    integral_sub wi (integrable_const _), integral, integral_const, measureReal_univ_eq_one,
    one_smul, integral_indicator sm, setIntegral_const, smul_eq_mul]
  change 1 - (1:ℝ) + μ.real S * 2 = 2 * μ.real S
  ring

theorem cut_on_component {p : ℕ} (P : RowLaw p) {L τ : ℝ} (ht : L ≤ τ) (x : Vec p)
    (hx : keepWeight P L x ≠ 0) : (∀ j, |x j| ≤ L) ∧ cutVec τ x = x := by
  have h (j : Fin p) : |x j| ≤ L := by
    by_contra! e
    have he : x ∈ discard L := Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ _, e⟩
    exact hx (indicator_of_not_mem (show x ∉ (discard L)ᶜ from fun h => h he) _)
  exact ⟨h,funext fun j => if_pos ((h j).trans ht)⟩

/-- One fixed positive-mass component works for all block lengths m and
simultaneously for all projected linear and quadratic frequencies. -/
theorem bounded_component (p : ℕ) {q M b ρ : ℝ} (hq : 0 < q) (bp : 0 < b)
    (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ ∀ P : RowLaw p, momentBound P q M → projectedGap P p b ρ →
      (P : Measure (Vec p)).real (discard L) ≤ (1-ρ)/4 ∧
      IsProbabilityMeasure (boundedLaw P L) ∧
      ∀ (m : ℕ) (J : Finset (Fin p)), J.Nonempty → ∀ (u v : Vec p) (r : ℝ),
        0 < r → r^2 ≤ ∑ j ∈ J, ((u j)^2+(v j)^2) →
        ‖phi (Measure.pi fun _ : Fin m => boundedLaw P L)
          (fun x => ∑ i, ∑ j ∈ J, (u j*x i j+v j*((x i j)^2-1)))‖ ≤
        exp (-(m:ℝ)*((1-((1+ρ)/2)^2)/8)*min 1 (r^2/b^2)) := by
  filter_upwards [discard_small p (M:=M) hq r1] with L hL
  refine ⟨hL.1,?_⟩
  intro P mom gap
  have mass := hL.2 P mom
  obtain ⟨wm,wi,wp,prob,werr⟩ := keepWeight_facts P L (by linarith)
  refine ⟨mass,prob,?_⟩
  intro m J hj u v r hr freq
  letI : IsProbabilityMeasure ((P : Measure (Vec p)).withDensity
      (fun x => ENNReal.ofReal (keepWeight P L x))) := prob
  apply AuditRevision.population_projection_plateau P J hj
    (by simpa using Finset.card_le_univ J) b ρ ((1+ρ)/2) bp r0 (by linarith) gap u v r hr
    freq ∅ MeasurableSet.empty (keepWeight P L) wm wi wp
    (fun x => ∑ j ∈ J, (u j*x j+v j*((x j)^2-1))) (by fun_prop) (fun _ _ => rfl)
  rw [werr, measureReal_empty]
  linarith

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.bounded_component
