import MixSmoothCross
import MixSplitInject
import MixR28Ratio
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient CutProjection ShiftedInversion MeasureTheory Real Filter Finset OperatorCylinder
open scoped BigOperators Topology
variable {p k n m s : ℕ} {q M b ρ L σ ε K : ℝ}
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω]

def perturbed (σ : ℝ) (X : Ω → V k) (z : Ω × V k) := X z.1 + σ • z.2

theorem perturbed_meas (σ : ℝ) {X : Ω → V k} (mx : Measurable X) :
    Measurable (perturbed σ X) := (mx.comp measurable_fst).add (measurable_const.smul measurable_snd)

theorem perturb_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → V k)
    (mx : Measurable X) (sp : 0 < σ) (S : Set (V k)) (ms : MeasurableSet S) :
    (μ.prod (freq k)).real (perturbed σ X ⁻¹' S) =
      ∫ y in S,density σ μ (fun _ => 1) X y := by
  have me := ms.preimage (perturbed_meas σ mx)
  rw [measureReal_def,Measure.prod_apply me,
    ←integral_toReal (measurable_measure_prodMk_left me).aemeasurable
      (ae_of_all _ fun y => measure_lt_top _ _),
    ← smoothed_event_bandwidth sp μ (fun _ => 1) X measurable_const (integrable_const _) mx S ms]
  simp only [one_mul]
  rfl

theorem acceptance_raw (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → V (p+p))
    (mx : Measurable X) (n : ℕ) (w : State p) (B : Set (Vec p)) (mb : MeasurableSet B) :
    (∫ x,accept Shield.denom B (w+inject n (X x)) ∂μ) =
      (μ.prod (freq (p+p))).real ((fun z => X z.1) ⁻¹' (scoreAt n w ⁻¹' B)) := by
  let S := X ⁻¹' (scoreAt n w ⁻¹' B)
  have ms : MeasurableSet S := mb.preimage ((scoreAt_meas n w).comp mx)
  have fst : MeasurePreserving Prod.fst (μ.prod (freq (p+p))) μ :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have eq (x : Ω) : accept Shield.denom B (w+inject n (X x)) = S.indicator (fun _ => (1:ℝ)) x := by
    change B.indicator (fun _ => (1:ℝ)) (scoreAt n w (X x)) = _
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show scoreAt n w (X x) ∈ B from h)]
    rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (show scoreAt n w (X x) ∉ B from h)]
  simp_rw [eq]
  rw [integral_indicator ms,setIntegral_const,smul_eq_mul,mul_one]
  exact (fst.measureReal_preimage ms.nullMeasurableSet).symm

theorem acceptance_smooth (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → V (p+p))
    (mx : Measurable X) (sp : 0 < σ) (n : ℕ) (w : State p) (B : Set (Vec p)) (mb : MeasurableSet B) :
    (∫ z, density σ μ (fun _ => 1) X z * accept Shield.denom B (w+inject n z)) =
      (μ.prod (freq (p+p))).real (perturbed σ X ⁻¹' (scoreAt n w ⁻¹' B)) := by
  let S := scoreAt n w ⁻¹' B
  let f := density σ μ (fun _ => 1) X
  have ms : MeasurableSet S := mb.preimage (scoreAt_meas n w)
  rw [perturb_integral μ X mx sp _ ms,←integral_indicator ms]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change f z * B.indicator (fun _ => (1:ℝ)) (scoreAt n w z) = S.indicator f z
  by_cases h : z ∈ S
  · rw [Set.indicator_of_mem (show scoreAt n w z ∈ B from h),Set.indicator_of_mem h,mul_one]
  rw [Set.indicator_of_not_mem (show scoreAt n w z ∉ B from h),Set.indicator_of_not_mem h,mul_zero]

theorem mismatch (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → V (p+p))
    (mx : Measurable X) (sp : 0 < σ) (np : 0 < n) (w : State p)
    (I : Fin p → Set ℝ) (hi : ∀ j, (I j).OrdConnected)
    (kn : 0 ≤ K) (ratio : ∀ t ε : ℝ, |ε| ≤ 1 → |Shield.denom (t+ε)/Shield.denom t-1| ≤ K*|ε|)
    {A T : ℝ} (near : σ*T ≤ 1)
    (bd : ∀ᵐ x ∂μ, ∀ j, |w.1 j + X x (Fin.castAdd p j)| ≤ A) :
    let B := {z : Vec p | ∀ j, z j ∈ I j}
    |(∫ x,accept Shield.denom B (w+inject n (X x)) ∂μ) -
      (∫ z, density σ μ (fun _ => 1) X z * accept Shield.denom B (w+inject n z))| ≤
      (freq (p+p)).real {z | T ≤ ‖z‖} +
      (μ.prod (freq (p+p))).real (perturbed σ X ⁻¹' tubes n w I (σ*T + A*(K*(σ*T)))) := by
  intro B
  have mb : MeasurableSet B := by
    simp only [B,Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hi i).measurableSet
  rw [acceptance_raw μ X mx n w B mb,acceptance_smooth μ X mx sp n w B mb]
  let ν := μ.prod (freq (p+p))
  let S := scoreAt n w ⁻¹' B
  let H := (fun z : Ω × V (p+p) => X z.1) ⁻¹' S
  let J := perturbed σ X ⁻¹' S
  let R := perturbed σ X ⁻¹' tubes n w I (σ*T + A*(K*(σ*T)))
  let U := {z : V (p+p) | T ≤ ‖z‖}
  let Q : Set (Ω × V (p+p)) := Prod.snd ⁻¹' U
  have mp : MeasurePreserving Prod.snd ν (freq (p+p)) :=
    ⟨measurable_snd,by unfold ν;rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  have us : MeasurableSet U := measurableSet_le measurable_const measurable_id.norm
  have eq : ν.real Q = (freq (p+p)).real U := mp.measureReal_preimage us.nullMeasurableSet
  have sub : ∀ᵐ z ∂ν, z ∈ symmDiff H J → z ∈ Q ∪ R := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae bd] with z hz
    intro diff
    by_cases h : T ≤ ‖z.2‖
    · exact Or.inl h
    right
    have sn : ‖σ • z.2‖ ≤ σ*T := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos sp]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) sp.le
    apply crosses_tubes np kn ratio w I hi (X z.1) (σ • z.2) sn near hz
    change ¬ (z ∈ H ↔ z ∈ J)
    rw [Set.mem_symmDiff] at diff
    tauto
  have sm : MeasurableSet S := mb.preimage (scoreAt_meas n w)
  have hm : MeasurableSet H := sm.preimage (mx.comp measurable_fst)
  have jm : MeasurableSet J := sm.preimage (perturbed_meas _ mx)
  have ne : ν.real (symmDiff H J) ≤ ν.real (Q ∪ R) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  exact (abs_measureReal_sub_le_measureReal_symmDiff hm.nullMeasurableSet jm.nullMeasurableSet).trans
    (ne.trans ((measureReal_union_le Q R).trans_eq (by rw [eq])))

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.mismatch
