import Wild45.Laws
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open SelfNormalized.WildWeights
structure Weight (ν : ProbabilityMeasure ℝ) : Prop where
  bounded : ∃ B : ℝ, 0 < B ∧ ∀ᵐ w ∂(ν : Measure ℝ), |w| ≤ B
  mean : (∫ w,w ∂(ν : Measure ℝ)) = 0
  square : raw ν 2 = 1
  cube : raw ν 3 = 1

theorem Match.weight (m : Match ν) : Weight ν :=
  ⟨m.bounded,m.mean,m.square,m.cube⟩

theorem weight1 : Weight W₁ := by
  obtain ⟨_,m,q,c,_⟩ := runOneMoments
  refine ⟨⟨3,by norm_num,?_⟩,?_,(actual1 _ (by fun_prop)).trans q,
    (actual1 _ (by fun_prop)).trans c⟩
  · change ∀ᵐ w ∂run1, |w| ≤ 3
    unfold run1 U
    rw [ae_map_iff (by fun_prop : Measurable (fun z : ℝ => 4*z-1)).aemeasurable (show MeasurableSet {w:ℝ | |w| ≤ 3} from measurableSet_le measurable_id.abs measurable_const)]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    change |4*z-1| ≤ 3
    exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  · simpa using (actual1 (fun z => z^1) (by fun_prop)).trans m

theorem weight2 : Weight W₂ := by
  obtain ⟨_,m,q,c,_⟩ := runTwoMoments
  refine ⟨⟨4,by norm_num,?_⟩,?_,(actual2 _ (by fun_prop)).trans q,
    (actual2 _ (by fun_prop)).trans c⟩
  · change ∀ᵐ w ∂run2, |w| ≤ 4
    have h : √(6:ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    unfold run2
    dsimp only
    rw [ae_add_measure_iff]
    constructor <;> apply Measure.smul_absolutelyContinuous.ae_le <;>
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz <;>
      exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  · simpa using (actual2 (fun z => z^1) (by fun_prop)).trans m

theorem Weight.int (m : Weight ν) {f : ℝ → ℝ} (cf : Continuous f) :
    Integrable f (ν : Measure ℝ) := by
  obtain ⟨B,_,hB⟩ := m.bounded
  have r := Measure.restrict_eq_self_of_ae_mem
    (s:=Set.Icc (-B) B) (μ:=(ν:Measure ℝ)) (hB.mono fun _ h => abs_le.mp h)
  have j : IntegrableOn f (Set.Icc (-B) B) (ν : Measure ℝ) := cf.integrableOn_Icc
  rwa [IntegrableOn,r] at j

theorem Weight.expect {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (m : Weight ν) {f : X → ℝ → ℝ} (cf : Continuous f.uncurry) :
    Continuous (fun x => ∫ w,f x w ∂(ν : Measure ℝ)) := by
  obtain ⟨B,_,hB⟩ := m.bounded
  have r := Measure.restrict_eq_self_of_ae_mem
    (s:=Set.Icc (-B) B) (μ:=(ν:Measure ℝ)) (hB.mono fun _ h => abs_le.mp h)
  have h := continuous_parametric_integral_of_continuous (μ:=(ν:Measure ℝ)) cf
    (isCompact_Icc (a:=-B) (b:=B))
  rwa [r] at h

end Wild45
