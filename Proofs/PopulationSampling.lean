import PhysicalAssembly
import CroppedEnvelope

noncomputable section
namespace SelfNormalized.PhysicalAssembly
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments PopulationAssembly RowCoefficient GrowingGaussian CutProjection ProjectionSummation RectangleSieve
open scoped BigOperators Topology

/-- All non-sampling hypotheses of the provisional population remainder are discharged in the kernel. -/
theorem high_order_of_sampling {s:ℕ} (ss:2≤s) {δ M κ K bC ρ:ℝ}
    (d0:0≤δ) (d1:δ≤1) (m0:0≤M) (kp:0<κ) (Kp:0<K)
    (samples:SamplingInputs s (s+1+δ) M κ K bC ρ) : HighOrderRemainder s δ M κ K bC ρ := by
  apply rate_of_sampling_and_rare ss d0 d1 m0 kp Kp _ samples
  have lo:(s+1:ℕ)≤(s:ℝ)+1+δ:=by push_cast;linarith
  have hi:(s:ℝ)+1+δ≤(s+2:ℕ):=by push_cast;linarith
  obtain ⟨C,cp,rc⟩:=cropped_joint_envelope s ss lo hi m0 kp Kp
  refine ⟨C,cp,?_⟩
  filter_upwards [rc] with D run
  intro n p m hn hp hm t w P A std mom sp fac I ord ib J
  exact run P A I hn hp hm std mom sp fac t (Or.inl w) ord ib J

theorem two_term_of_sampling {δ M κ K bC ρ:ℝ} (d0:0≤δ) (d1:δ≤1) (m0:0≤M) (kp:0<κ) (Kp:0<K)
    (samples:SamplingInputs 2 (3+δ) M κ K bC ρ) : HighOrderRemainder 2 δ M κ K bC ρ := by
  apply high_order_of_sampling (by decide) d0 d1 m0 kp Kp
  convert samples using 1 <;> norm_num
end SelfNormalized.PhysicalAssembly
