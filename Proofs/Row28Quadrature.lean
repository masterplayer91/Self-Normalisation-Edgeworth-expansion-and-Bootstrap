import ShortGaussDirections
/-! Uniform quadrature for a row's Taylor term and clipping correction. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter RowCoefficient
open scoped BigOperators Topology Matrix ContDiff ENNReal
variable {p s r n : ℕ} {κ K M δ q : ℝ}

abbrev Seg := ↥(Set.Icc (0:ℝ) 1)
def segμ : Measure Seg := (volume : Measure ℝ).comap Subtype.val
abbrev Slot28 := Bool × Seg
abbrev Choices (r : ℕ) := Fin r → Slot28

def upd (i : Fin r) (b : Bool) (w : Choices r × Seg) : Choices r :=
  Function.update w.1 i (b,w.2)

theorem upd_cont (i : Fin r) (b : Bool) : Continuous (upd i b) :=
  (continuous_update («π» :=fun _ : Fin r => Slot28) i).comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

theorem seg_prob : IsProbabilityMeasure segμ := by
  constructor
  unfold segμ
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  simp [Seg]
  change volume (Set.Icc (0:ℝ) 1) = 1
  simp

def quad : List (Fin r) → Measure (Choices r)
  | [] => Measure.dirac (fun _ => (true,⟨0,by constructor <;> norm_num⟩))
  | i::l => (2:ℝ≥0∞)⁻¹ • (((quad l).prod segμ).map (upd i true) +
      ((quad l).prod segμ).map (upd i false))

instance quad_prob (l : List (Fin r)) : IsProbabilityMeasure (quad l) := by
  letI := seg_prob
  induction l with
  | nil => rw [quad]; infer_instance
  | cons i l ih =>
    letI : IsProbabilityMeasure (quad l) := ih
    constructor
    rw [quad,Measure.smul_apply,Measure.add_apply,Measure.map_apply (upd_cont i true).measurable
      MeasurableSet.univ,Measure.map_apply (upd_cont i false).measurable MeasurableSet.univ]
    simp only [Set.preimage_univ,measure_univ,smul_eq_mul,one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)

theorem compact_int {α : Type} [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (cf : Continuous f) : Integrable f μ :=
  cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem quad_cons (i : Fin r) (l : List (Fin r)) (f : Choices r → ℝ) (cf : Continuous f) :
    (∫ w, f w ∂quad (i::l)) =
    ∫ w, ((∫ a : Seg, f (upd i true (w,a)) ∂segμ) + (∫ a : Seg, f (upd i false (w,a)) ∂segμ)) / 2 ∂quad l := by
  letI := seg_prob
  let μ := (quad l).prod segμ
  have g (b : Bool) : Integrable (fun w => f (upd i b w)) μ :=
    compact_int (cf.comp (upd_cont i b))
  rw [quad,integral_smul_measure,integral_add_measure (compact_int cf) (compact_int cf),
    integral_map (upd_cont i true).measurable.aemeasurable cf.aestronglyMeasurable,
    integral_map (upd_cont i false).measurable.aemeasurable cf.aestronglyMeasurable,
    integral_prod _ (g true),integral_prod _ (g false),integral_div,
    integral_add (g true).integral_prod_left (g false).integral_prod_left]
  simp [div_eq_mul_inv,mul_comm]

end SelfNormalized.FixedEndpoint.Short
