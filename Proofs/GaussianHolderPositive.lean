import GaussianHolderDomination

noncomputable section
namespace SelfNormalized.GaussianHolderHeat.BinaryIntervals
open Real Finset Filter MeasureTheory ProbabilityTheory Specification Experiments PopulationAssembly
open scoped BigOperators Topology

/-- Gaussian interpolation monotonicity with all derivative and domination
hypotheses discharged for the actual positively regularized binary profiles. -/
theorem interpolation_monotone {p : ℕ} (d : BinaryIntervals (p+1)) (P : RowLaw (p+1))
    {κ : ℝ} (row : standardRows P) (sp : spectralBounds P κ d.K)
    (fac : ∀i j,(∑ l,d.A i l*d.A j l)=correl P i j) :
    MonotoneOn (interpolation d.A d.K d.u d.v d.lo d.hi) (Set.Ioo 0 1) := by
  let μ := standardArray (p+1)
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have e : interpolation d.A d.K d.u d.v d.lo d.hi = (fun t=>∫g,d.value t g ∂μ) := by
    funext t; exact integral_congr_ae (Eventually.of_forall (fun g=>(d.value_eq t g).symm))
  rw [e]
  have r (t : ℝ) (ht : t∈Set.Ioo (0:ℝ) 1) :
      DifferentiableAt ℝ (fun τ=>∫g,d.value τ g ∂μ) t ∧ 0≤deriv (fun τ=>∫g,d.value τ g ∂μ) t := by
    obtain ⟨ε,hε,sub,env,ie,bd⟩:=d.local_domination t ht
    have m := d.meas_fields t
    have f := d.strip_bounds (fun _ : Vec (p+1)=>t) id (cut:=t) ht.1 (fun _=>le_rfl)
    have fI : Integrable (d.value t) μ := (integrable_const f.1.choose).mono' m.1.aestronglyMeasurable (Eventually.of_forall f.1.choose_spec.2)
    have dr : ∀g τ, τ∈Metric.ball t ε → HasDerivAt (fun θ=>d.value θ g) (d.change τ g) τ :=
      fun g τ hτ => d.velocity τ (sub τ hτ) g
    have am : ∀ᶠ τ in 𝓝 t,AEStronglyMeasurable (d.value τ) μ := Eventually.of_forall (fun τ=>(d.meas_fields τ).1.aestronglyMeasurable)
    constructor
    · exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) hε am fI m.2.2.2.2.aestronglyMeasurable
       (Eventually.of_forall (fun g τ ht=>bd g τ ht)) ie (Eventually.of_forall (fun g τ ht=>dr g τ ht))).2.differentiableAt
    · have gs (j : Fin (p+1)) (r : Vec p) (x : ℝ) := latent_gradient_der d.phi (d.first t) (d.second t) d.A
       (scale t) t j r x (fun j=>(d.scalardata t ht.1 j).2.1) (fun j=>(d.scalardata t ht.1 j).2.2.1)
      exact interpolation_derivative_nonneg d.value d.change (d.time t) (fun j=>d.grad j t) (fun j=>d.curv j t)
        (σ:=scale t) (t:=t) (sqrt_pos.mpr (sub_pos.mpr ht.2)) hε env am fI m.2.2.2.2 bd ie dr (fun _=>rfl)
        (d.parabolic P row sp fac ht.1) gs m.2.1 ⟨_,f.2.1.choose_spec.2⟩ m.2.2.1
        (fun j=>⟨_,(f.2.2.1 j).choose_spec.2⟩) m.2.2.2.1 (fun j=>⟨_,(f.2.2.2 j).choose_spec.2⟩)
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun t ht=>(r t ht).1.continuousAt.continuousWithinAt)
  · intro t ht;exact (r t (interior_subset ht)).1.differentiableWithinAt
  · intro t ht;exact (r t (interior_subset ht)).2

/-- Gaussian generalized Hölder for all strictly positive binary coordinate
tests of bounded intervals, with arbitrary correlation under R ≤ K I. -/
theorem positive_binary_holder {p : ℕ} (d : BinaryIntervals (p+1)) (P : RowLaw (p+1))
    {κ : ℝ} (row : standardRows P) (sp : spectralBounds P κ d.K)
    (fac : ∀i j,(∑ l,d.A i l*d.A j l)=correl P i j) :
    (∫g,∏j,(intervalValue (d.u j) (d.v j) (d.lo j) (d.hi j) (correlatedObservation d.A g j))^(d.K⁻¹) ∂standardArray (p+1))
       ≤ ∏j,(d.u j+d.v j*(ScalarEdgeworth.gaussianCdf (d.hi j)-ScalarEdgeworth.gaussianCdf (d.lo j)))^(d.K⁻¹) := by
  have diag (i) : (d.A*d.A.transpose) i i=1 := by simpa [Matrix.mul_apply] using (fac i i).trans (row i).2
  exact binary_holder_of_monotone _ _ _ _ _ _ d.kpos diag d.order d.outPos d.inPos (d.interpolation_monotone P row sp fac)

end SelfNormalized.GaussianHolderHeat.BinaryIntervals
