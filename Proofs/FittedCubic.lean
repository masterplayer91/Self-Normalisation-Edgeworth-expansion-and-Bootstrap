import Self_Normalized_Bootstrap

open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {Ω:Type*} [MeasurableSpace Ω]

/-- Conditional expectation with a specified observation fixed in its own slot.
It integrates all other rows using the same row probability. -/
def faceContinuation (μ:Measure Ω) {N:ℕ} (F:(Fin (N+1)→Ω)→ℝ)
    (i:Fin (N+1)) (z:Ω):ℝ :=
  ∫ v:Fin N→Ω, F (i.insertNth z v) ∂Measure.pi (fun _=>μ)

/-- Product disintegration for a signed mark attached to the same sample used
in the fitted decision. -/
theorem marked_face_split (μ:Measure Ω)[IsProbabilityMeasure μ] {N:ℕ}
    (F:(Fin (N+1)→Ω)→ℝ)(mf:Measurable F)(fb:∀x,|F x|≤1)
    (v:Ω→ℝ)(mv:Measurable v)(iv:Integrable v μ)(i:Fin (N+1)):
    (∫ x, v (x i)*F x ∂Measure.pi (fun _:Fin (N+1)=>μ))
      =∫ z, v z*faceContinuation μ F i z ∂μ := by
  let ν:=Measure.pi (fun _:Fin N=>μ)
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (N+1)=>Ω) i
  let g:=fun x:Ω×(Fin N→Ω)=>v x.1*F (e.symm x)
  have me:Measurable e.symm:=e.symm.measurable
  have mg:Measurable g:=(mv.comp measurable_fst).mul (mf.comp me)
  haveI:IsProbabilityMeasure ν:=Measure.pi.instIsProbabilityMeasure _
  have mfst:MeasurePreserving Prod.fst (μ.prod ν) μ:=⟨measurable_fst,Measure.fst_prod⟩
  have ig:Integrable g (μ.prod ν):=by
    apply ((mfst.integrable_comp iv.abs.aestronglyMeasurable).mpr iv.abs).mono' mg.aestronglyMeasurable
    filter_upwards with x; change ‖v x.1*F (e.symm x)‖≤|v x.1|
    rw [Real.norm_eq_abs,abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (fb _)
  have pr:(fun x:Fin (N+1)→Ω=>v (x i)*F x)=fun x=>g (e x):=by
    funext x;dsimp only [g];rw [e.symm_apply_apply];rfl
  rw [pr,(measurePreserving_piFinSuccAbove (fun _ : Fin (N+1)=>μ) i).integral_comp' g,integral_prod g ig]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [g,faceContinuation]
  rw [integral_const_mul]
  rfl

/-- Removing the mean mark before integration costs one row displacement.
The integrability assumption on the product is exactly degree four for a
cubic tensor mark and a linear row displacement. -/
theorem centered_continuation (μ:Measure Ω) [IsProbabilityMeasure μ]
    (d A w:Ω→ℝ)(mA:Measurable A)(md:Measurable d)
    (id':Integrable d μ)(iw:Integrable w μ)(ipa:Integrable (fun x=>d x*A x) μ)
    (dc:∫x,d x ∂μ=0)(v ε:ℝ)(εp:0≤ε)
    (shift:∀x,|d x| * |A x-v|≤ε*w x):
    |∫x,d x*A x ∂μ|≤ε*∫x,w x ∂μ := by
  have c:=integral_mul_const (μ:=μ) v d
  rw [dc,zero_mul] at c
  have ig:Integrable (fun x=>d x*A x-d x*v) μ:=ipa.sub (id'.mul_const _)
  have eq: (∫x,d x*A x-d x*v ∂μ)=∫x,d x*A x ∂μ:=by rw [integral_sub ipa (id'.mul_const _),c,sub_zero]
  rw [←eq,←integral_const_mul]
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ig.norm (iw.const_mul ε)
  filter_upwards with x
  rw [Real.norm_eq_abs,←mul_sub,abs_mul]
  exact shift x

/-- Quantitative replacement of the fitted raw moment by the population
moment in the first-order coverage correction.  Each observation occurs in
the statistic itself. Uniformity only concerns the continuation after the
other rows have been averaged. -/
theorem marked_covariance (μ:Measure Ω)[IsProbabilityMeasure μ] {N:ℕ}
    (F:(Fin (N+1)→Ω)→ℝ)(mf:Measurable F)(fb:∀x,|F x|≤1)
    (d w:Ω→ℝ)(md:Measurable d)(id':Integrable d μ)(iw:Integrable w μ)
    (dc:∫x,d x ∂μ=0)(v:Fin (N+1)→ℝ){h:ℝ}(hp:0≤h)
    (shift:∀i x,|d x| * |faceContinuation μ F i x-v i|≤h*w x):
    |(h/(N+1))* ∫x:(Fin (N+1)→Ω),(∑i,d (x i))*F x ∂Measure.pi (fun _=>μ)| ≤
      h^2*∫x,w x ∂μ := by
  let ν:=Measure.pi (fun _:Fin (N+1)=>μ)
  let ω:=Measure.pi (fun _:Fin N=>μ)
  haveI:IsProbabilityMeasure ν:=Measure.pi.instIsProbabilityMeasure _
  haveI:IsProbabilityMeasure ω:=Measure.pi.instIsProbabilityMeasure _
  have bounded(i)(x):|faceContinuation μ F i x|≤1:=by
    unfold faceContinuation
    rw [←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    simpa [ω] using integral_mono_of_nonneg (μ:=ω) (f:=fun z=>‖F (i.insertNth x z)‖)
      (Filter.Eventually.of_forall fun _=>norm_nonneg _) (integrable_const (1:ℝ)) (by filter_upwards with z;exact fb _)
  have conme(i:Fin (N+1)):Measurable (faceContinuation μ F i):=by
    let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (N+1)=>Ω) i
    exact ((mf.comp e.symm.measurable).stronglyMeasurable.integral_prod_right' (ν:=ω)).measurable
  have iidInt(i:Fin (N+1)):Integrable (fun x:Fin (N+1)→Ω=> d (x i)*F x) ν:=by
    have pi_i:MeasurePreserving (fun x:Fin (N+1)→Ω=>x i) ν μ:=by
      classical
      refine ⟨measurable_pi_apply i,?_⟩
      ext S hs
      rw [Measure.map_apply (measurable_pi_apply i) hs]
      change (Measure.pi (fun _ : Fin (N+1)=> μ)) ((Function.eval i : (Fin (N+1) → Ω) → Ω) ⁻¹' S) = μ S
      rw [← univ_pi_update_univ,Measure.pi_pi]
      have eq(j:Fin (N+1)): μ (Function.update (fun _ : Fin (N+1)=>univ) i S j)=if j=i then μ S else 1:=by by_cases h:j=i <;>simp [h,Function.update]
      simp only [eq,Finset.prod_ite_eq',Finset.mem_univ,if_true]
    apply (((pi_i.integrable_comp id'.aestronglyMeasurable).mpr id').abs).mono' (((md.comp (measurable_pi_apply i)).mul mf).aestronglyMeasurable)
    filter_upwards with x
    change ‖d (x i)*F x‖≤|d (x i)|
    rw [Real.norm_eq_abs,abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (fb _)
  have one(i:Fin (N+1)):|(∫x,d (x i)*F x ∂ν)|≤h*∫x,w x ∂μ:=by
    rw [show (∫x,d (x i)*F x ∂ν)=(∫z,d z*faceContinuation μ F i z ∂μ) by exact marked_face_split μ F mf fb d md id' i]
    apply centered_continuation μ d _ w (conme i) md id' iw _ dc (v i) h hp (shift i)
    apply id'.abs.mono' (md.mul (conme i)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (bounded i x)
  have n0:0<((N:ℝ)+1):=by positivity
  change |h/((N:ℝ)+1)*(∫x:(Fin (N+1)→Ω),(∑i,d (x i))*F x ∂ν)|≤_
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _=>iidInt i),abs_mul,abs_of_nonneg (div_nonneg hp n0.le)]
  have sb:= (Finset.abs_sum_le_sum_abs (fun i:Fin (N+1)=>∫x,d (x i)*F x ∂ν) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _=>one i)
  apply (mul_le_mul_of_nonneg_left sb (div_nonneg hp n0.le)).trans_eq
  simp [Finset.sum_const,nsmul_eq_mul];field_simp;ring
end SelfNormalized.EmpiricalCalibration
