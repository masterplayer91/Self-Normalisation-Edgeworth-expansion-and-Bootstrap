import EmpiricalRankLaws
import PopulationMatchedRows
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalRankEvents

/-- For fixed p, the bound on marginal real q-th moments controls the
supremum norm with explicit constant p. -/
theorem norm_moment {p:ℕ} [NeZero p] (P:RowLaw p) {q M:ℝ} (hq:0≤q)
    (mom:momentBound P q M) :
    Integrable (fun x:Vec p=>‖x‖^q) (P:Measure (Vec p)) ∧
    (∫x:Vec p,‖x‖^q ∂(P:Measure (Vec p)))≤p*M := by
  have dom (x:Vec p) : ‖x‖^q ≤ ∑i,|x i|^q := by
    obtain ⟨j,hj,hm⟩ := Finset.exists_max_image Finset.univ (fun i:Fin p=>|x i|) Finset.univ_nonempty
    have nn:‖x‖≤|x j|:=(pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
      (fun i=>by simpa only [Real.norm_eq_abs] using hm i (Finset.mem_univ i))
    exact (Real.rpow_le_rpow (norm_nonneg _) nn hq).trans (Finset.single_le_sum
      (f:=fun i=>|x i|^q) (fun i _=>Real.rpow_nonneg (abs_nonneg _) _) hj)
  have iss:=integrable_finset_sum Finset.univ (fun i _=>(mom i).1)
  have ii : Integrable (fun x:Vec p=>‖x‖^q) (P:Measure (Vec p)) := by
    apply iss.mono' (measurable_id.norm.pow_const q).aestronglyMeasurable
    filter_upwards with x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using dom x
  refine ⟨ii,(integral_mono ii iss dom).trans ?_⟩
  rw [integral_finset_sum _ (fun i _=>(mom i).1)]
  simpa using (Finset.sum_le_sum (s:=univ) (fun i _=>(mom i).2))

/-- Expectations of any unit-bounded function can change by at most twice
the mismatch probability. This also covers the complex polynomial phases. -/
theorem phase_coupling {p:ℕ} (J:Measure (Vec p×Vec p)) [IsProbabilityMeasure J]
    (f:Vec p→ℂ) (mf:Measurable f) (bd:∀x,‖f x‖≤1) :
    ‖(∫x,f x ∂J.map Prod.snd)-(∫x,f x ∂J.map Prod.fst)‖≤2*J.real {z|z.1≠z.2} := by
  let B:Set (Vec p×Vec p):={z|z.1≠z.2}
  have mb : MeasurableSet B := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have meas (g:Vec p×Vec p→Vec p)(mg:Measurable g):Integrable (fun z=>f (g z)) J :=
    (integrable_const (μ:=J) (1:ℝ)).mono' (mf.comp mg).aestronglyMeasurable (ae_of_all _ fun z=>bd _)
  rw [integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable,
    ←integral_sub (meas Prod.snd measurable_snd) (meas Prod.fst measurable_fst)]
  have ii : Integrable (B.indicator (fun _=> (2:ℝ))) J := (integrable_const _).indicator mb
  have est := norm_integral_le_of_norm_le ii (f:=fun z=>f z.2-f z.1) (ae_of_all _ fun z=>by
    by_cases h:z∈B
    · rw [indicator_of_mem h]
      exact (norm_sub_le ..).trans (by linarith [bd z.2,bd z.1])
    · have e:z.1=z.2:=not_not.mp h
      simp only [indicator_of_not_mem h,e,sub_self,norm_zero,le_refl])
  exact est.trans_eq (by rw [integral_indicator mb,setIntegral_const];simp [B,mul_comm,smul_eq_mul])

/-- One bounded centered parent works for the four actual empirical coverage
events at every central level. The loss also controls all polynomial phases
simultaneously, with no dependence on the lift degree. -/
theorem common_bounded_parent {p:ℕ} [NeZero p] (P:RowLaw p) {q M u:ℝ} (hq:1≤q)
    (std:standardRows P) (mom:momentBound P q M) (hu:0<u) (budget:1+(p:ℝ)*M≤u^q) :
    ∃ Q:RowLaw p,
      (∫x:Vec p,x ∂(Q:Measure (Vec p)))=0 ∧ (∀ᵐ x ∂(Q:Measure (Vec p)),‖x‖≤u) ∧
      (∀ (n:ℕ) [NeZero n] (j:Method) {η a:ℝ}, 0<η → η≤1/2 → a∈Icc η (1-η) →
        |coverage P (rule (n:=n) j η) a-coverage Q (rule (n:=n) j η) a| ≤
          2*(n:ℝ)*((1+(p:ℝ)*M)/u^q)) ∧
      (∀f:Vec p→ℂ, Measurable f → (∀x,‖f x‖≤1) →
        ‖(∫x,f x ∂(Q:Measure (Vec p)))-(∫x,f x ∂(P:Measure (Vec p)))‖≤4*((1+(p:ℝ)*M)/u^q)) ∧
      (∀v:ℝ, 0<v → v≤q → ∀f:Vec p→ℝ, Measurable f → (∀x,|f x|≤‖x‖^v) →
        |(∫x,f x ∂(Q:Measure (Vec p)))-(∫x,f x ∂(P:Measure (Vec p)))| ≤ 3*(1+(p:ℝ)*M)*u^(v-q)) := by
  let μ:Measure (Vec p):=P
  haveI:IsProbabilityMeasure μ:=P.2
  obtain ⟨hQ,mQ⟩:=norm_moment P (zero_le_one.trans hq) mom
  let d:=(1+(∫x:Vec p,‖x‖^q ∂μ))/u^q
  have den:=Real.rpow_pos_of_pos hu q
  have cost:d≤(1+(p:ℝ)*M)/u^q := div_le_div_of_nonneg_right (by dsimp [μ];linarith) den.le
  have cap:d≤1 := cost.trans ((div_le_one den).2 budget)
  have ii:Integrable (fun x:Vec p=>x) μ:=by
    apply ((integrable_const (μ:=μ) (1:ℝ)).add hQ).mono' measurable_id.aestronglyMeasurable
    filter_upwards with x
    change ‖x‖≤1+‖x‖^q
    by_cases lo:‖x‖≤1
    · linarith [Real.rpow_nonneg (norm_nonneg x) q]
    · have e:=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge lo) hq
      rw [Real.rpow_one] at e;linarith
  have mean:(∫x:Vec p,x ∂μ)=0:=by
    ext i
    have e:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin p=>ℝ) i).integral_comp_comm ii
    exact e.symm.trans (std i).1
  let J:=CenteredTruncation.coupling μ u q
  haveI : IsProbabilityMeasure J := CenteredTruncation.coupling_probability μ hu cap
  let Q:RowLaw p:=⟨J.map Prod.snd,isProbabilityMeasure_map measurable_snd.aemeasurable⟩
  have left:J.map Prod.fst=μ:=CenteredTruncation.first_marginal μ hu cap
  have bad:J.real {z|z.1≠z.2}≤2*d:=CenteredTruncation.mismatch μ hu (by linarith) cap hQ
  refine ⟨Q,CenteredTruncation.centered μ hu cap,CenteredTruncation.bounded μ hu hq cap ii mean hQ,?_,?_,?_⟩
  · intro n _ j η a ep eu ha
    have ap:=ep.trans_le ha.1
    have au:a≤1:=by linarith [ha.2]
    let A:Set (Rows n p):={x|rule j η x a}
    have ma:MeasurableSet A:=by
      have e:A={x|pivot j η x<a}:=Set.ext (fun x=>rule_iff j x ep (by linarith) ap au)
      rw [e];exact measurableSet_lt (pivot_measurable j η) measurable_const
    have h:=CenteredTruncation.product_event_comparison J n A ma
    rw [left] at h
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left (bad.trans (mul_le_mul_of_nonneg_left cost (by norm_num))) (Nat.cast_nonneg n)])
  · intro f mf b
    have h:=phase_coupling J f mf b
    rw [left] at h
    exact h.trans (by nlinarith only [bad,cost])
  · intro v vp vq f mf b
    exact (CenteredTruncation.moment_comparison μ hu hq vp vq cap ii mean hQ f mf b).trans
      (mul_le_mul_of_nonneg_right (by linarith only [mQ]) (Real.rpow_nonneg hu.le _))
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.common_bounded_parent
