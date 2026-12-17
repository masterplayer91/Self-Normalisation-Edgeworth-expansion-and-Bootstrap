import ComponentLaw
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TrueBoundedComponent
open PolynomialBandShift EmpiricalFrequency

theorem ae_retained {n p:ℕ}(K:ℝ)(z:Fin n→V p)(nz:(retained K z).Nonempty):
    ∀ᵐi ∂retainedLaw K z nz,i∈retained K z:=by
  classical
  let S:=retained K z
  rw [ae_iff]
  change (PMF.uniformOfFinset S nz).toMeasure {i|i∉S}=0
  rw [PMF.toMeasure_uniformOfFinset_apply nz {i|i∉S} (Set.toFinite _).measurableSet]
  simp [S]
  ext i;simp

/-- Uniform square-moment bound for the actual normalized retained law,
independently of outliers among the other indices. -/
theorem centered_mark_moments {p k d:ℕ}(F:Frame p k d)(K D:ℝ):
    ∃U:ℝ,0≤U ∧ ∀{n:ℕ}(z:Fin n→V p)(nz:(retained K z).Nonempty)(m:V p),‖m‖≤D →
      let Q:=retainedLaw K z nz
      let v:=fun i a=>features F i (z a+m)
      let mean:=fun i=>∫a,v i a ∂Q
      ∀i,MemLp (fun a=>v i a-mean i) 2 Q ∧ (∫a,v i a-mean i ∂Q)=0 ∧
        (∫a,(v i a-mean i)^2 ∂Q)≤U:=by
  obtain ⟨M,M0,bd⟩:=bounded_features F (K+D)
  refine ⟨(2*M)^2,sq_nonneg _,?_⟩
  intro n z nz m md Q v mean i
  have b:∀ᵐ a ∂Q,‖v i a‖≤M:=by
    filter_upwards [ae_retained K z nz] with a ha
    exact bd _ ((norm_add_le ..).trans (add_le_add (Finset.mem_filter.mp ha).2 md)) i
  have hi:MemLp (v i) 2 Q:=MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable M b
  have integ:=hi.integrable (by norm_num)
  have mb:‖mean i‖≤M:=by
    simpa [mean] using (norm_integral_le_of_norm_le_const (μ:=Q) b)
  have hdiff:MemLp (fun a=>v i a-mean i) 2 Q:=hi.sub (memLp_const _)
  refine ⟨hdiff,by rw [integral_sub integ (integrable_const _)];simp [mean],?_⟩
  have en:∀ᵐa ∂Q,(v i a-mean i)^2≤(2*M)^2:=by
    filter_upwards [b] with a ab
    have bound:‖v i a-mean i‖≤2*M:=(norm_sub_le ..).trans (by linarith)
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) bound 2
  exact (integral_mono_ae hdiff.integrable_sq (integrable_const _) en).trans_eq (by simp)
end SelfNormalized.TrueBoundedComponent
