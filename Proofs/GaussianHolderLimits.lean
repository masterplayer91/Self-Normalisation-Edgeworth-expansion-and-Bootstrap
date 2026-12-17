import GaussianHolderChains

noncomputable section
namespace SelfNormalized.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification Experiments PopulationAssembly
open scoped BigOperators Topology

private theorem cdf_lo : Tendsto gaussianCdf atBot (𝓝 0) := by
  have e : (cdf (gaussianReal 0 1) : ℝ → ℝ)=gaussianCdf := funext (fun x => cdf_eq_real _ _)
  exact e ▸ tendsto_cdf_atBot (gaussianReal 0 1)
private theorem cdf_hi : Tendsto gaussianCdf atTop (𝓝 1) := by
  have e : (cdf (gaussianReal 0 1) : ℝ → ℝ)=gaussianCdf := funext (fun x => cdf_eq_real _ _)
  exact e ▸ tendsto_cdf_atTop (gaussianReal 0 1)

private theorem halfspace_endpoint0 (a q : ℝ) (h : q≠a) (x : ℝ→ℝ) (hx : Tendsto x (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun τ => halfSpace a τ (x τ)) (𝓝[>] 0) (𝓝 (if q<a then 1 else 0)) := by
  have hs0 : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hs0, mem_of_superset self_mem_nhdsWithin (fun y (hy : y∈Set.Ioi (0:ℝ)) => Real.sqrt_pos.mpr hy)⟩
  have hd := tendsto_inv_nhdsGT_zero.comp hs
  have ha := (tendsto_const_nhds (x:=a)).sub hx
  by_cases side : q<a
  · rw [if_pos side]
    simpa [halfSpace,div_eq_mul_inv,Function.comp_def] using cdf_hi.comp (ha.pos_mul_atTop (sub_pos.mpr side) hd)
  · rw [if_neg side]
    have opp : a<q := lt_of_le_of_ne (le_of_not_gt side) h.symm
    simpa [halfSpace,div_eq_mul_inv,Function.comp_def] using cdf_lo.comp (ha.neg_mul_atTop (sub_neg.mpr opp) hd)

def intervalValue (u v a b x : ℝ) := if a<x ∧ x≤b then u+v else u

theorem interval_endpoint0 (u v a b q : ℝ) (hab : a≤b) (ha : q≠a) (hb : q≠b)
    (x : ℝ→ℝ) (hx : Tendsto x (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun τ => intervalProfile u v a b τ (x τ)) (𝓝[>] 0) (𝓝 (intervalValue u v a b q)) := by
  have h := ((tendsto_const_nhds (x:=u)).add ((tendsto_const_nhds (x:=v)).mul (halfspace_endpoint0 b q hb x hx))).add
    ((tendsto_const_nhds (x:=-v)).mul (halfspace_endpoint0 a q ha x hx))
  convert h using 2
  unfold intervalValue
  by_cases qa : q<a
  · have qb : q<b := qa.trans_le hab
    simp [qa,qb,not_lt_of_ge qa.le]
  · have aq : a<q := lt_of_le_of_ne (le_of_not_gt qa) ha.symm
    by_cases qb : q<b
    · simp [qa,qb,aq,qb.le]
    · have bq : b<q := lt_of_le_of_ne (le_of_not_gt qb) hb.symm
      simp [qa,qb,aq,not_le_of_gt bq]

private theorem interval_measurable (u v a b t : ℝ) : Measurable (intervalProfile u v a b t) := by
  have cdfM : Measurable gaussianCdf := (continuous_iff_continuousAt.mpr (fun x => (cdf_derivative x).continuousAt)).measurable
  unfold intervalProfile halfSpace
  fun_prop

private theorem corr_measurable {p} (A : Matrix (Fin p) (Fin p) ℝ) : Measurable (correlatedObservation A) := by
  unfold correlatedObservation;fun_prop

/-- Every actual Gaussian factor coordinate has its scalar N(0,1) law, hence
neither endpoint of a fixed interval has mass in the correlated vector. -/
theorem avoid_boundaries {p} (A : Matrix (Fin p) (Fin p) ℝ) (diag : ∀j,(A*A.transpose) j j=1) (a b : Vec p) :
    ∀ᵐ g ∂standardArray p, ∀j, correlatedObservation A g j≠a j ∧ correlatedObservation A g j≠b j := by
  classical
  apply ae_all_iff.mpr;intro j
  have h := ProjectedSandwich.factorLaw_marginal A diag j
  rw [ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply j) (show Measurable A.mulVec by unfold Matrix.mulVec dotProduct;fun_prop)] at h
  change (standardArray p).map (fun g => correlatedObservation A g j)=gaussianReal 0 1 at h
  have m := (measurable_pi_apply j).comp (corr_measurable A)
  have hu (y : ℝ) : ∀ᵐ g ∂standardArray p,correlatedObservation A g j ≠ y := by
    have E : ∀ᵐ x ∂(standardArray p).map (fun g => correlatedObservation A g j), x ≠ y := by
      rw [h,ae_iff];simp
      exact gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero (measure_singleton y)
    exact (ae_map_iff (p:=fun x : ℝ=>x≠y) m.aemeasurable (measurableSet_singleton y).compl).mp E
  exact (hu (a j)).and (hu (b j))

/-- The actual Gaussian interpolation, in the multiplicative normalization. -/
def interpolation {p} (A : Matrix (Fin p) (Fin p) ℝ) (K : ℝ) (u v a b : Vec p) (t : ℝ) :=
  ∫ g, ∏j,(intervalProfile (u j) (v j) (a j) (b j) t (latent A (sqrt (1-t)) g j))^(K⁻¹) ∂standardArray p

private theorem meas_interp_term {p} (A : Matrix (Fin p) (Fin p) ℝ) (K t : ℝ) (u v a b : Vec p) :
  Measurable (fun g => ∏j,(intervalProfile (u j) (v j) (a j) (b j) t (latent A (sqrt (1-t)) g j))^(K⁻¹)) := by
  refine Finset.measurable_prod _ (fun j _ => ?_)
  have m : Measurable (fun g => intervalProfile (u j) (v j) (a j) (b j) t (latent A (sqrt (1-t)) g j)) := (interval_measurable (u j) (v j) (a j) (b j) t).comp
             (measurable_const.mul ((measurable_pi_apply j).comp (corr_measurable A)))
  exact m.pow_const _

private theorem bound_interp_term {p} (A : Matrix (Fin p) (Fin p) ℝ) (K t : ℝ) (u v a b : Vec p)
    (hK : 0<K) (hO : ∀j,a j≤b j) (hu : ∀j,0<u j) (hv : ∀j,0<u j+v j) (g : Vec p) :
  ‖∏j,(intervalProfile (u j) (v j) (a j) (b j) t (latent A (sqrt (1-t)) g j))^(K⁻¹)‖ ≤
    ∏j,(max (u j) (u j+v j))^(K⁻¹) := by
  have pos (j : Fin p) := (lt_min (hu j) (hv j)).trans_le
      (profile_interval_bounds (t:=t) (x:=latent A (sqrt (1-t)) g j) (hO j)).1
  rw [Real.norm_eq_abs,abs_of_nonneg (prod_nonneg (fun j _ => Real.rpow_nonneg (pos j).le _))]
  refine prod_le_prod (fun j _=>Real.rpow_nonneg (pos j).le _) (fun j _ => Real.rpow_le_rpow (pos j).le ?_ (inv_nonneg.mpr hK.le))
  exact (profile_interval_bounds (t:=t) (x:=latent A (sqrt (1-t)) g j) (hO j)).2

/-- Strong endpoint identification by dominated convergence under the actual
correlated Gaussian factor; boundary sets are discharged from the marginal law. -/
theorem interpolation_endpoint0 {p} (A : Matrix (Fin p) (Fin p) ℝ) (K : ℝ) (u v a b : Vec p)
    (hK : 0<K) (diag : ∀j,(A*A.transpose) j j=1) (hO : ∀j,a j≤b j) (hu : ∀j,0<u j) (hv : ∀j,0<u j+v j) :
    Tendsto (interpolation A K u v a b) (𝓝[>] 0)
      (𝓝 (∫g,∏j,(intervalValue (u j) (v j) (a j) (b j) (correlatedObservation A g j))^(K⁻¹) ∂standardArray p)) := by
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ∏j,(max (u j) (u j+v j))^(K⁻¹))
  · exact Eventually.of_forall (fun _=> (meas_interp_term A K _ u v a b).aestronglyMeasurable)
  · exact Eventually.of_forall (fun _ => Eventually.of_forall (bound_interp_term A K _ u v a b hK hO hu hv))
  · exact integrable_const _
  · filter_upwards [avoid_boundaries A diag a b] with g hg
    apply tendsto_finset_prod; intro j _
    have lim : Tendsto (fun t => latent A (sqrt (1-t)) g j) (𝓝[>] (0:ℝ)) (𝓝 (correlatedObservation A g j)) := by
      simpa [latent] using (((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0)))).sqrt.mul_const (correlatedObservation A g j))
    exact (interval_endpoint0 _ _ _ _ _ (hO j) (hg j).1 (hg j).2 _ lim).rpow_const (Or.inr (inv_nonneg.mpr hK.le))

/-- At the other endpoint the latent normal argument vanishes, giving the
product of scalar marginal expectations. -/
theorem interpolation_endpoint1 {p} (A : Matrix (Fin p) (Fin p) ℝ) (K : ℝ) (u v a b : Vec p)
    (hK : 0<K) (hO : ∀j,a j≤b j) (hu : ∀j,0<u j) (hv : ∀j,0<u j+v j) :
    Tendsto (interpolation A K u v a b) (𝓝 (1:ℝ))
      (𝓝 (∏j,(u j+v j*(gaussianCdf (b j)-gaussianCdf (a j)))^(K⁻¹))) := by
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have cdfC : Continuous gaussianCdf := continuous_iff_continuousAt.mpr fun x => (cdf_derivative x).continuousAt
  have hc (d q : ℝ) : Tendsto (fun t => gaussianCdf ((d-sqrt (1-t)*q)/sqrt t)) (𝓝 (1:ℝ)) (𝓝 (gaussianCdf d)) := by
    have lim : ContinuousAt (fun t:ℝ=>(d-sqrt (1-t)*q)/sqrt t) 1 := by fun_prop (disch:=norm_num)
    simpa using cdfC.continuousAt.tendsto.comp lim.tendsto
  have e : (∫ _ : Vec p, ∏ j,(u j+v j*(gaussianCdf (b j)-gaussianCdf (a j)))^(K⁻¹) ∂standardArray p)
      = ∏ j,(u j+v j*(gaussianCdf (b j)-gaussianCdf (a j)))^(K⁻¹) := by simp
  rw [←e]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ∏j,(max (u j) (u j+v j))^(K⁻¹))
  · exact Eventually.of_forall (fun _=> (meas_interp_term A K _ u v a b).aestronglyMeasurable)
  · exact Eventually.of_forall (fun _ => Eventually.of_forall (bound_interp_term A K _ u v a b hK hO hu hv))
  · exact integrable_const _
  · apply Eventually.of_forall; intro g;apply tendsto_finset_prod;intro j _
    have hi := ((tendsto_const_nhds (x:=u j)).add ((tendsto_const_nhds (x:=v j)).mul (hc (b j) (correlatedObservation A g j)))).add
       ((tendsto_const_nhds (x:=-v j)).mul (hc (a j) (correlatedObservation A g j)))
    apply Tendsto.rpow_const _ (Or.inr (inv_nonneg.mpr hK.le))
    convert hi using 2; ring

end SelfNormalized.GaussianHolderHeat
