import GaussianHolderLimits

noncomputable section
namespace SelfNormalized.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification Experiments PopulationAssembly
open scoped BigOperators Topology

/-- Conversion from monotonicity in the open time interval into Gaussian Hölder
for strictly positive binary coordinate tests, including both actual endpoints. -/
theorem binary_holder_of_monotone {p} (A : Matrix (Fin p) (Fin p) ℝ) (K : ℝ) (u v a b : Vec p)
    (hK : 0<K) (diag : ∀j,(A*A.transpose) j j=1) (hO : ∀j,a j≤b j) (hu : ∀j,0<u j) (hv : ∀j,0<u j+v j)
    (mono : MonotoneOn (interpolation A K u v a b) (Set.Ioo 0 1)) :
    (∫g,∏j,(intervalValue (u j) (v j) (a j) (b j) (correlatedObservation A g j))^(K⁻¹) ∂standardArray p)
       ≤ ∏j,(u j+v j*(gaussianCdf (b j)-gaussianCdf (a j)))^(K⁻¹) := by
  have left := interpolation_endpoint0 A K u v a b hK diag hO hu hv
  have one : Tendsto (fun x : ℝ => 1-x) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0)))
  have right := (interpolation_endpoint1 A K u v a b hK hO hu hv).comp one
  apply le_of_tendsto_of_tendsto left right
  have ht : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1/2 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,ht] with x hx hx'
  change 0<x at hx
  change interpolation A K u v a b x ≤ interpolation A K u v a b (1-x)
  exact mono ⟨hx,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)

end SelfNormalized.GaussianHolderHeat
