import EmpiricalUniformDensity
open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary

private theorem co_meas {p:ℕ}(i:Fin p):Measurable (fun y:EV p=>y i):=(measurable_pi_apply i).comp (EuclideanSpace.measurableEquiv (Fin p)).measurable

/-- Bounded centered support for a population or empirical component supplies the
moments of its actual grouped, noised law; the component is assumed bounded almost surely. -/
theorem supported_group_moments {p:ℕ}[NeZero p](μ:Measure (EV p))[IsProbabilityMeasure μ]
    (B:ℝ)(bp:0<B)(supp:∀ᵐ x ∂μ,∀i,|x i|≤B)
    (cent:∀i,∫x,x i ∂μ=0)(m k:ℕ){h:ℝ}(hp:|h|≤1)(scale:(m:ℝ)*h^2≤1):
    Integrable (fun y:EV p=>‖y‖^k) (groupLaw μ m h) ∧
    (∫ y:EV p,‖y‖^k ∂groupLaw μ m h)≤
      B^k*((sqrt p)^k*(p:ℝ)*((k.factorial:ℝ)*exp 1*(2*exp 1))):=by
  let g:=fun (i:Fin p)(y:EV p)=>(min B (max (-B) (y i)))/B
  have mg(i):Measurable (g i):=by dsimp [g];exact (measurable_const.min (measurable_const.max (co_meas i))).div_const _
  have bg(i)(y:EV p):|g i y|≤1:=by
    dsimp [g];rw [abs_div,abs_of_pos bp,div_le_iff₀ bp,one_mul]
    apply abs_le.mpr
    exact ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  have gg(i):g i =ᵐ[μ] fun y=>y i/B:=by
    filter_upwards [supp] with y hy;dsimp [g];rw [max_eq_right (abs_le.mp (hy i)).1,min_eq_right (abs_le.mp (hy i)).2]
  have mc(i):∫ y,g i y ∂μ=0:=by rw [integral_congr_ae (gg i)];simp [div_eq_mul_inv,integral_mul_const,cent i]
  let G:=fun (x:Fin m→EV p)=>(EuclideanSpace.measurableEquiv (Fin p)).symm (fun j=>h*∑l,g j (x l))
  let P:=Measure.pi (fun _:Fin m=>μ)
  let F:=fun (x:Fin m→EV p)=>h • ∑l,x l
  have mg':Measurable G:=by apply (EuclideanSpace.measurableEquiv _).symm.measurable.comp;fun_prop
  have mf:Measurable F:=by dsimp [F];fun_prop
  obtain ⟨iG,bG⟩:=group_moments μ g mg mc bg m k hp scale
  have eqv:F =ᵐ[P] fun x=>B • G x:=by
    have allv:∀ᵐ x:Fin m→EV p ∂P,∀l i,g i (x l)=(x l i)/B:=by
      apply ae_all_iff.mpr;intro l;exact (EmpiricalMoments.projection_preserves μ l).quasiMeasurePreserving.ae (ae_all_iff.mpr gg)
    filter_upwards [allv] with x hx;ext i
    dsimp only [F,G];simp only [PiLp.smul_apply,smul_eq_mul]
    have eval_sum:(∑l,x l) i=∑l,x l i:=(map_sum (PiLp.projₗ (p:=2) (𝕜:=ℝ) (β:=fun _:Fin p=>ℝ) i) x Finset.univ)
    change h*(∑l,x l) i=B*(h*∑l,g i (x l))
    rw [eval_sum];simp_rw [hx _ _,←Finset.sum_div];field_simp <;> ring
  have integμ:Integrable (fun y:EV p=>‖y‖^k) (P.map G):=iG
  have ig:Integrable (fun x:Fin m→EV p=>‖G x‖^k) P:=(integrable_map_measure (continuous_norm.pow k).aestronglyMeasurable mg'.aemeasurable).1 integμ
  have eqn:(fun x=>‖F x‖^k)=ᵐ[P]fun x=>B^k*‖G x‖^k:=by filter_upwards [eqv] with x hx;rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos bp,mul_pow]
  have iff:Integrable (fun x:Fin m→EV p=>‖F x‖^k) P:=(ig.const_mul (B^k)).congr eqn.symm
  refine ⟨(integrable_map_measure (continuous_norm.pow k).aestronglyMeasurable mf.aemeasurable).2 iff,?_⟩
  change (∫y:EV p,‖y‖^k ∂P.map F)≤_
  change (∫y:EV p,‖y‖^k ∂P.map G)≤_ at bG
  rw [integral_map mg'.aemeasurable (continuous_norm.pow k).aestronglyMeasurable] at bG
  rw [integral_map mf.aemeasurable (continuous_norm.pow k).aestronglyMeasurable,integral_congr_ae eqn,integral_const_mul]
  exact mul_le_mul_of_nonneg_left bG (by positivity)

end SelfNormalized.EmpiricalOrdinary
