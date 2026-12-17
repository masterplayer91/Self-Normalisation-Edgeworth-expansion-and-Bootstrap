import EmpiricalGroupFrequency
open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open SelfNormalized.FittedEnvelope

/-- Comparison of Euclidean powers with marginal powers, including k=0.
This allows every Fourier integration-by-parts degree with a fixed p. -/
theorem euclid_pow_dominant {p:ℕ}[NeZero p](v:EuclideanSpace ℝ (Fin p))(k:ℕ):
    ‖v‖^k≤(sqrt p)^k*∑j,(1+|v j|)^k:=by
  obtain ⟨j,hj,mx⟩:=Finset.exists_max_image Finset.univ (fun i:Fin p=>|v i|) Finset.univ_nonempty
  have sq:‖v‖^2=∑ i,(v i)^2:=by simpa [Real.norm_eq_abs,sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _:Fin p=>ℝ) v
  have sb:‖v‖^2≤(p:ℝ)*(|v j|)^2:=by
    rw [sq];apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _:Fin p=>(|v j|)^2) (fun i hi=>by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (mx i hi) 2)).trans_eq
    simp [nsmul_eq_mul]
  have norm:‖v‖≤sqrt p * |v j|:=by
    have ns:(sqrt p*|v j|)^2=(p:ℝ)*|v j|^2:=by rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [sb,ns,norm_nonneg v,mul_nonneg (sqrt_nonneg (p:ℝ)) (abs_nonneg (v j))]
  apply (pow_le_pow_left₀ (norm_nonneg v) norm k).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ (abs_nonneg _) (show |v j|≤1+|v j| by linarith) k).trans
    (Finset.single_le_sum (f:=fun i=>(1+|v i|)^k) (fun i _=>by positivity) hj)

/-- All needed fixed moments of the normalized multivariate bounded-component
group sums. The replication count can be any m with m h²≤1. -/
theorem group_moments {p:ℕ}[NeZero p]{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (g:Fin p→Ω→ℝ)(mg:∀i,Measurable (g i))(centered:∀i,∫x,g i x ∂μ=0)
    (bounded:∀i x,|g i x|≤1)(m k:ℕ){h:ℝ}(hp:|h|≤1)(scale:(m:ℝ)*h^2≤1):
    let G:=fun (x:Fin m→Ω)=>(EuclideanSpace.measurableEquiv (Fin p)).symm
      (fun j=>h*∑l,g j (x l))
    let ν:=(Measure.pi (fun _:Fin m=>μ)).map G
    Integrable (fun x:EuclideanSpace ℝ (Fin p)=>‖x‖^k) ν ∧
    (∫x:EuclideanSpace ℝ (Fin p),‖x‖^k ∂ν)≤
      (sqrt p)^k*(p:ℝ)*((k.factorial:ℝ)*exp 1*(2*exp 1)):=by
  intro G ν
  let P:=Measure.pi (fun _:Fin m=>μ)
  let F:=fun (j:Fin p)(x:Fin m→Ω)=>(1+|h*∑l,g j (x l)|)^k
  have mG:Measurable G:=by apply (EuclideanSpace.measurableEquiv _).symm.measurable.comp;fun_prop
  have mF(j):Measurable (F j):=by dsimp [F];fun_prop
  have iF(j):Integrable (F j) P:=by
    apply (integrable_const (μ:=P) ((1+(m:ℝ))^k)).mono' (mF j).aestronglyMeasurable
    filter_upwards with x
    dsimp [F];rw [abs_of_nonneg (by positivity:0≤(1+|h*∑l,g j (x l)|)^k)]
    apply pow_le_pow_left₀ (by positivity) _ k;apply add_le_add_left
    rw [abs_mul]
    have e:|∑l,g j (x l)|≤(m:ℝ):=(Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (s:=Finset.univ) (fun l _=>bounded j (x l))).trans_eq (by simp))
    simpa only [one_mul] using mul_le_mul hp e (abs_nonneg _) zero_le_one
  have H(j):(∫x,F j x ∂P)≤(k.factorial:ℝ)*exp 1*(2*exp 1):=
    bounded_block_moment μ (g j) (mg j) (bounded j) (centered j) m k h hp scale
  let b:=fun x:Fin m→Ω=>(sqrt p)^k*∑j,F j x
  have ib:Integrable b P:=(integrable_finset_sum _ fun i _=>iF i).const_mul _
  have bd(x:Fin m→Ω):‖G x‖^k≤b x:=euclid_pow_dominant (G x) k
  have ig:Integrable (fun x:Fin m→Ω=>‖G x‖^k) P:=ib.mono' (mG.norm.pow_const k).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) k)];exact bd x)
  refine ⟨(integrable_map_measure (continuous_norm.pow k).aestronglyMeasurable mG.aemeasurable).2 ig,?_⟩
  change (∫y,‖y‖^k ∂(P.map G))≤_
  rw [integral_map mG.aemeasurable (continuous_norm.pow k).aestronglyMeasurable]
  apply (integral_mono ig ib bd).trans
  dsimp only [b];rw [integral_const_mul,integral_finset_sum _ (fun j _=>iF j)]
  have v:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>H j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left v (by positivity:0≤(sqrt (p:ℝ))^k)

end SelfNormalized.EmpiricalOrdinary
