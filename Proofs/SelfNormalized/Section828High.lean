import SelfNormalized.Section828Mollify
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}

variable {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
variable {ι:Type} [Fintype ι] {Z:X→ℂ} {Y:X→(ι→ℝ)}
  {f k:(ι→ℝ)→ℂ} {K:(ι→ℝ)→ℝ} {C A:ℝ}

/-- No differentiability or density assumptions on Y. A uniform Fourier
bound against all linear phases transfers to a compact Lipschitz multiplier.
The integer m controls only the auxiliary smoothing. -/
theorem nuisance_test (ι:Type) [Fintype ι]:
    ∃C:ℝ,0<C ∧ ∀m:ℕ,0<m → ∀{X:Type} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ], ∀(Z:X→ℂ) (Y:X→(ι→ℝ)) (f:(ι→ℝ)→ℂ) (A B L:ℝ),
    Measurable Z → Integrable Z μ → Measurable Y →
    0≤A → 0≤B → 0≤L → Measurable f → Integrable f volume → (∀v,‖f v‖≤B) →
    (∀v w,‖f v-f w‖≤L*‖v-w‖) →
    (∀v,‖∫x,Z x*dualPhase v (Y x) ∂μ‖≤A) →
    ‖∫x,Z x*f (Y x) ∂μ‖≤(∫x,‖Z x‖ ∂μ)*((L+2*B*C)/(m:ℝ)^2)+
      (∫v,‖f v‖)*volume.real (Metric.closedBall (0:ι→ℝ) ((m:ℝ)^4))*A:=by
  obtain ⟨C,cp,u⟩:=exists_band_noise ι
  refine ⟨C,cp,?_⟩
  intro m mp X inst μ ip Z Y f A B L zm zi ym an bn ln fm fi fb lip cf
  obtain ⟨k,K,kc,ki,kb,cut,cc,ii,kn,mass,tail,inv⟩:=u m mp
  let V:=∫v,‖k v‖
  have bound (y:ι→ℝ): ‖(K y:ℂ)‖≤V:=by
    rw [←inv]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [V,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one])
  let G:=fun x v=>Z x*(K (Y x-v):ℂ)*f v
  have gm:Measurable (Function.uncurry G):=by unfold Function.uncurry G;fun_prop
  have gi:Integrable (Function.uncurry G) (μ.prod volume):=by
    refine ((zi.norm.mul_const V).mul_prod fi.norm).mono' gm.aestronglyMeasurable ?_
    filter_upwards with y
    simp only [Function.uncurry,G,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)) (norm_nonneg _)
  have i:Integrable (fun x=>Z x*f (Y x)) μ:=by
    refine (zi.norm.mul_const B).mono' (zm.mul (fm.comp ym)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (fb _) (norm_nonneg _)
  let D:=(L+2*B*C)/(m:ℝ)^2
  have a:‖(∫x,Z x*f (Y x) ∂μ)-(∫x,∫v,G x v ∂volume ∂μ)‖≤(∫x,‖Z x‖ ∂μ)*D:=by
    have left:Integrable (fun x=>∫v,G x v) μ:=gi.integral_prod_left
    rw [←integral_sub i left,←integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (i.sub left).norm (zi.norm.mul_const D) ?_)
    intro x
    change ‖Z x*f (Y x)-(∫v,G x v)‖≤‖Z x‖*D
    simp only [G,mul_assoc,integral_const_mul,←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (mollify_close mass ii kn bn ln fm fb lip tail (Y x)) (norm_nonneg _)
  have b:‖∫x,∫v,G x v ∂volume ∂μ‖≤(∫v,‖f v‖)*V*A:=by
    rw [integral_integral_swap gi]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono gi.integral_prod_right.norm ((fi.norm.mul_const V).mul_const A) ?_).trans_eq ?_)
    · intro v
      change ‖∫x,G x v ∂μ‖≤‖f v‖*V*A
      unfold G
      rw [integral_mul_const,norm_mul,mul_comm _ ‖f v‖,mul_assoc]
      exact mul_le_mul_of_nonneg_left (phase_kernel zm zi ym kc.measurable ki inv cf (-v)) (norm_nonneg _)
    simp only [integral_mul_const]
  have tri (y z:ℂ):‖y‖≤‖y-z‖+‖z‖:=by simpa using norm_add_le (y-z) z
  exact (tri _ _).trans (add_le_add a (b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (phase_cutoff kb ki cut) (integral_nonneg fun _=>norm_nonneg _)) an)))

#print axioms nuisance_test

end SelfNormalized.TwoRunBounds.Pop
end
