import MovingBlockDensity
import FittedNormalization
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal FourierTransform
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary ShapeInverse
/-- Remove the scalar change of Fourier convention from actual probabilities and
derivative L1 estimates. Surface probabilities are computed in the original space. -/
theorem physical_density_transfer {p j:ℕ}(P:Measure (EV p))(c:ℝ)(cp:0<c)(c1:c≤1)
    (f:EV p→ℝ)(pos:∀x,0≤f x)(sm:ContDiff ℝ j f)
    (id:∀A:Set (EV p),MeasurableSet A → (P.map (fun x=>c • x)).real A=∫x in A,f x)
    (ig:Integrable (fun x=>‖iteratedFDeriv ℝ j f x‖)):
    let g:=fun x:EV p=>c^p*f (c • x)
    (∀x,0≤g x) ∧ ContDiff ℝ j g ∧ (∀A:Set (EV p),MeasurableSet A →P.real A=∫x in A,g x) ∧
    Integrable (fun x=>‖iteratedFDeriv ℝ j g x‖) ∧
    (∫x,‖iteratedFDeriv ℝ j g x‖)≤∫x,‖iteratedFDeriv ℝ j f x‖:=by
  intro g
  have coeff:0<c^p:=pow_pos cp _
  let T:=c • ContinuousLinearMap.id ℝ (EV p)
  have tb:‖T‖≤1:=T.opNorm_le_bound zero_le_one (fun x=>by change ‖c • x‖≤_;rw [norm_smul,Real.norm_eq_abs,abs_of_pos cp];exact mul_le_mul_of_nonneg_right c1 (norm_nonneg _))
  have gs:ContDiff ℝ j g:=contDiff_const.mul (sm.comp T.contDiff)
  have d(x):‖iteratedFDeriv ℝ j g x‖≤c^p*‖iteratedFDeriv ℝ j f (c • x)‖:=by
    let F:=fun x=>f (T x)
    have FD:ContDiff ℝ j F:=sm.comp T.contDiff
    change ‖iteratedFDeriv ℝ j (fun x=>c^p • F x) x‖≤_
    rw [iteratedFDeriv_const_smul_apply' FD.contDiffAt]
    have sc:=norm_smul (c^p) (iteratedFDeriv ℝ j (fun x=>f (T x)) x)
    rw [Real.norm_eq_abs,abs_of_pos coeff] at sc
    apply sc.le.trans;apply mul_le_mul_of_nonneg_left _ coeff.le
    simpa only [zero_add] using affine_jet_norm (r:=j) le_rfl f sm T tb 0 x
  have im:Integrable (fun x:EV p=>c^p*‖iteratedFDeriv ℝ j f (c • x)‖):=((integrable_comp_smul_iff volume (fun x=>‖iteratedFDeriv ℝ j f x‖) cp.ne').mpr ig).const_mul _
  have gg:Integrable (fun x=>‖iteratedFDeriv ℝ j g x‖):=im.mono' ((gs.continuous_iteratedFDeriv (by simp)).norm.aestronglyMeasurable) (ae_of_all _ fun x=>by simpa using d x)
  have calcT(F:EV p→ℝ):c^p*(∫x,F (c • x))=∫x,F x:=by
    rw [Measure.integral_comp_smul_of_nonneg volume F c (hR:=cp.le),smul_eq_mul]
    simp only [EV,finrank_euclideanSpace_fin];field_simp
  refine ⟨fun x=>mul_nonneg coeff.le (pos _),gs,?_,gg,(integral_mono gg im d).trans_eq ?_⟩
  · intro A am
    let U:={z:EV p|c⁻¹ • z∈A}
    have um:MeasurableSet U:=(by fun_prop:Measurable (fun x:EV p=>c⁻¹ • x)) am
    have ct(x:EV p):c • x∈U↔x∈A:=by simp [U,smul_smul,cp.ne']
    have prob:=id U um
    rw [measureReal_def,Measure.map_apply (by fun_prop:Measurable (fun x:EV p=>c • x)) um] at prob
    have sets:(fun x:EV p=>c • x) ⁻¹' U=A:=Set.ext ct
    rw [sets] at prob
    apply prob.trans
    rw [←integral_indicator um,←integral_indicator am,←calcT (U.indicator f),←integral_const_mul]
    apply integral_congr_ae;filter_upwards with z
    by_cases az:z∈A
    · simp [az,ct z|>.mpr az,g]
    · simp [az,mt (ct z).mp az]
  · rw [integral_const_mul,calcT (fun y=>‖iteratedFDeriv ℝ j f y‖)]
end SelfNormalized.OrdinaryCLT
