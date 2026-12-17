import GaussianCountClosure

noncomputable section
namespace SelfNormalized.GaussianCountClosure
open Filter Finset MeasureTheory ProbabilityTheory Real RectangleSieve ProjectionSummation
open Specification Experiments PopulationAssembly ScalarEdgeworth GaussianHolderHeat
open scoped BigOperators Topology

/-- Any bounded interval agrees with the corresponding half-open interval away
from its endpoints. This includes empty sets, singletons and all endpoint conventions. -/
private theorem interval_endpoints (I : Set ℝ) (conn : I.OrdConnected) (lo : BddBelow I) (up : BddAbove I) :
    ∃ a b : ℝ, a≤b ∧ ∀ x, x≠a → x≠b → (x∈I ↔ x∈Set.Ioc a b) := by
  by_cases empty : I.Nonempty
  · refine ⟨sInf I,sSup I,csInf_le_csSup lo up empty,?_⟩
    intro x hx hy
    constructor
    · intro hi; exact ⟨lt_of_le_of_ne (csInf_le lo hi) hx.symm,le_csSup up hi⟩
    · intro hi
      obtain ⟨a,ha,hax⟩:=exists_lt_of_csInf_lt empty hi.1
      obtain ⟨b,hb,hxb⟩:=exists_lt_of_lt_csSup empty (lt_of_le_of_ne hi.2 hy)
      exact conn.out ha hb ⟨hax.le,hxb.le⟩
  · rw [Set.not_nonempty_iff_eq_empty] at empty
    exact ⟨0,0,le_rfl,by simp [empty]⟩

/-- The two coordinate-pattern laws coincide across arbitrary choices of finite
endpoint conventions under the actual correlated Gaussian factor. -/
theorem weight_of_endpoint_agreement {p} (A : Matrix (Fin p) (Fin p) ℝ) (diag : ∀j,(A*A.transpose) j j=1)
    (I : Fin p→Set ℝ) (a b : Vec p)
    (eq : ∀ j x, x≠a j → x≠b j → (x∈I j ↔ x∈Set.Ioc (a j) (b j))) :
    gaussianWeight A I=gaussianWeight A (fun j=>Set.Ioc (a j) (b j)) := by
  funext T
  apply measureReal_congr
  filter_upwards [avoid_boundaries A diag a b] with g h
  have e : violations I (correlatedObservation A g)=violations (fun j=>Set.Ioc (a j) (b j)) (correlatedObservation A g) := by
    ext j
    simp only [violations,exitPattern,mem_filter,mem_univ,true_and,Set.mem_compl_iff]
    exact not_congr (eq j _ (h j).1 (h j).2)
  exact congrArg (fun X => X=T) e

theorem countHolder_bounded_intervals {p : ℕ} (P : RowLaw (p+1)) (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ)
    {κ K : ℝ} (hK : 0<K) (row : standardRows P) (sp : spectralBounds P κ K)
    (fac : ∀i j,(∑ l,A i l*A j l)=correl P i j) (I : Fin (p+1)→Set ℝ)
    (ord : ∀j,(I j).OrdConnected) (lo : ∀j,BddBelow (I j)) (up : ∀j,BddAbove (I j)) :
    let G:=gaussianWeight A I
    CountHolder G (fun j=>intersection G {j}) K := by
  classical choose a b h ab using fun j => interval_endpoints (I j) (ord j) (lo j) (up j)
  have diag (i) : (A*A.transpose) i i=1 := by simpa [Matrix.mul_apply] using (fac i i).trans (row i).2
  change CountHolder (gaussianWeight A I) (fun j=>intersection (gaussianWeight A I) {j}) K
  rw [weight_of_endpoint_agreement A diag I a b ab]
  exact countHolder_Ioc P A hK row sp fac a b h

/-- Intersect each interval with the cube of radius m. -/
def clip {p} (I : Fin p→Set ℝ) (m : ℕ) := fun j=>I j∩Set.Icc (-(m:ℝ)) (m:ℝ)

private theorem clip_pattern_eventually {p} (I:Fin p→Set ℝ) (x : Vec p) :
    ∀ᶠ m : ℕ in atTop, violations (clip I m) x=violations I x := by
  classical
  have e (j : Fin p) : ∀ᶠ m:ℕ in atTop, |x j|≤(m:ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop |x j|)
  filter_upwards [eventually_all.mpr e] with m hm
  ext j
  simp only [clip,violations,exitPattern,mem_filter,mem_univ,true_and,Set.mem_compl_iff,
            Set.mem_inter_iff,Set.mem_Icc]
  simp [le_trans (neg_le_neg (hm j)) (neg_abs_le _),le_trans (le_abs_self _) (hm j)]

/-- Actual Gaussian exact-pattern probabilities converge under cube truncation.
No rate and no independence of the factor coordinates is required. -/
theorem clip_weight_limit {p} (A : Matrix (Fin p) (Fin p) ℝ) (I : Fin p→Set ℝ)
    (hI : ∀j,MeasurableSet (I j)) (T : Finset (Fin p)) :
    Tendsto (fun m : ℕ=>gaussianWeight A (clip I m) T) atTop (𝓝 (gaussianWeight A I T)) := by
  let μ:=standardArray p
  letI : IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let f := fun (H : Fin p→Set ℝ) => (fun g=>violations H (correlatedObservation A g)) ⁻¹' {T}
  have corr : Measurable (correlatedObservation A) := by unfold correlatedObservation;fun_prop
  have ms (H : Fin p→Set ℝ) (h:∀j,MeasurableSet (H j)) : MeasurableSet (f H) :=
    (measurable_pattern H h T).preimage corr
  have hclip (m : ℕ) (j : Fin p) : MeasurableSet (clip I m j) := (hI j).inter measurableSet_Icc
  have mg (H : Fin p→Set ℝ) (h:∀j,MeasurableSet (H j)) : gaussianWeight A H T = ∫x, (f H).indicator (fun _=>(1:ℝ)) x ∂μ := by
    rw [integral_indicator_const _ (ms H h),smul_eq_mul,mul_one];rfl
  simp_rw [mg _ (hclip _),mg _ hI]
  apply tendsto_integral_filter_of_dominated_convergence (fun _=> (1:ℝ))
  · exact Eventually.of_forall (fun m=>(measurable_const.indicator (ms _ (hclip m))).aestronglyMeasurable)
  · apply Eventually.of_forall; intro m; apply Eventually.of_forall; intro x
    by_cases hx : x∈f (clip I m) <;> simp [hx]
  · exact integrable_const _
  · apply Eventually.of_forall;intro x
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [clip_pattern_eventually I (correlatedObservation A x)] with m hm
    have hmem : x∈f (clip I m) ↔ x∈f I := by
      change (violations (clip I m) (correlatedObservation A x)=T) ↔ (violations I (correlatedObservation A x)=T);rw [hm]
    by_cases h0 : x∈f I
    · rw [Set.indicator_of_mem h0,Set.indicator_of_mem (hmem.mpr h0)]
    · rw [Set.indicator_of_not_mem h0,Set.indicator_of_not_mem (fun h=>h0 (hmem.mp h))]

/-- Genuine Gaussian product inequalities for arbitrary hyper-rectangle
coordinates, with no boundedness or endpoint convention restriction. -/
theorem countHolder_intervals {p : ℕ} (P : RowLaw (p+1)) (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ)
    {κ K : ℝ} (hK : 0<K) (row : standardRows P) (sp : spectralBounds P κ K)
    (fac : ∀i j,(∑ l,A i l*A j l)=correl P i j) (I : Fin (p+1)→Set ℝ)
    (ord : ∀j,(I j).OrdConnected) (hI : ∀j,MeasurableSet (I j)) :
    let G:=gaussianWeight A I
    CountHolder G (fun j=>intersection G {j}) K := by
  classical
  let W := gaussianWeight A I
  let Ws := fun m=>gaussianWeight A (clip I m)
  have h (m : ℕ) : CountHolder (Ws m) (fun j=>intersection (Ws m) {j}) K :=
    countHolder_bounded_intervals P A hK row sp fac (clip I m)
      (fun j=>by letI := ord j;unfold clip;infer_instance)
      (fun j=> bddBelow_Icc.mono Set.inter_subset_right) (fun j=> bddAbove_Icc.mono Set.inter_subset_right)
  have lim (T) : Tendsto (fun m=>Ws m T) atTop (𝓝 (W T)) := clip_weight_limit A I hI T
  have ints (j : Fin (p+1)) : Tendsto (fun m=>intersection (Ws m) {j}) atTop (𝓝 (intersection W {j})) :=
    tendsto_finset_sum _ (fun T _=>(lim T).mul_const _)
  have gen (z : ℝ) : Tendsto (fun m=>countMoment (Ws m) z) atTop (𝓝 (countMoment W z)) :=
    tendsto_finset_sum _ (fun T _=>(lim T).mul_const _)
  constructor
  · apply le_of_tendsto_of_tendsto (lim ∅) _ (Eventually.of_forall (fun m=>(h m).zeroCount))
    exact tendsto_finset_prod _ (fun j _=>(tendsto_const_nhds.sub (ints j)).rpow_const (Or.inr (inv_nonneg.mpr hK.le)))
  · intro z hz
    apply le_of_tendsto_of_tendsto (gen z) _ (Eventually.of_forall (fun m=>(h m).transform z hz))
    exact tendsto_finset_prod _ (fun j _=>(tendsto_const_nhds.add (tendsto_const_nhds.mul (ints j))).rpow_const (Or.inr (inv_nonneg.mpr hK.le)))

end SelfNormalized.GaussianCountClosure
