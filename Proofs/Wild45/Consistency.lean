import Wild45.DoubleLimit
import Wild45.RankLimit
import Wild45.CutTransfer
import Wild45.TwoRuns
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open Design (near)
theorem cutoff_consistent {R : Rule}
    (h : ∀ a ∈ Set.Ioo η (1-η), ∀ᶠ u in 𝓝 0,
      Tendsto (fun p => critical R η a p.X) (near u) (𝓝 (limitCritical R η u a))) :
    CutoffConsistency R η := by
  intro a ha
  have neg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).neg
  have both := (h a ha).and (neg.eventually (h a ha))
  filter_upwards [both.filter_mono nhdsWithin_le_nhds] with x hx
  intro u hu
  apply Origin.bad_tends
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl
  · exact hx.1
  · exact hx.2

theorem single_consistent (T : Target) (m : Weight ν) (ep : 0 < η) :
    CutoffConsistency (.single T ν) η := by
  apply cutoff_consistent
  intro a ha
  obtain ⟨t,rfl⟩ := base_attain T (ep.trans ha.1) (ha.2.trans (by linarith))
  apply Eventually.of_forall
  intro u
  rw [limitCritical,limitQ T m u (ep.trans ha.1)]
  exact Design.direct_limit T m u (ep.trans ha.1)

theorem double_consistent (T : Target) (m : Weight ν) (ep : 0 < η) :
    CutoffConsistency (.doubleFit T ν) η := by
  apply cutoff_consistent
  intro a ha
  obtain ⟨t,rfl⟩ := base_attain T (ep.trans ha.1) (ha.2.trans (by linarith))
  filter_upwards [level_near T m ep ha] with u hu
  exact Design.double_limit T m ep hu.1 hu.2

theorem two_consistent (ep : 0 < η) : CutoffConsistency twoRun η := by
  apply cutoff_consistent
  intro a ha
  exact Eventually.of_forall fun u =>
    Design.two_limit weight1 weight2 η u (ep.trans ha.1) (ha.2.trans (by linarith))

end Wild45
