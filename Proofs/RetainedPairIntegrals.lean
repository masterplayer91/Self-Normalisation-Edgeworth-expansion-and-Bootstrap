import ActualThreeRows
open MeasureTheory Real Set Finset
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E Ω:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
abbrev PrimArgs (E:Type*) := E×E×E
def markCore (f:E→ℝ)(v:PrimArgs E×E):ℝ:=primitiveRem v.1.1 v.1.2.1 v.1.2.2 f v.2
theorem markCore_smooth {f:E→ℝ}{r:ℕ}(sf:ContDiff ℝ (r+2:ℕ) f):ContDiff ℝ r (markCore f):=by
  have s:ContDiff ℝ r f:=sf.of_le (by exact_mod_cast (show r≤r+2 by omega))
  have s1:ContDiff ℝ (r+1:ℕ) (fderiv ℝ f):=sf.fderiv_right (by exact_mod_cast (show r+1+1≤r+2 by omega))
  have s2:ContDiff ℝ r (fderiv ℝ (fderiv ℝ f)):=s1.fderiv_right (by simp)
  have eq:markCore f=fun v:PrimArgs E×E=>f (v.2+(v.1.1+v.1.2.1+v.1.2.2))-
      (f v.2+fderiv ℝ f v.2 (v.1.1+v.1.2.1)+fderiv ℝ (fderiv ℝ f) v.2 v.1.1 v.1.1/2):=by
    funext v;unfold markCore primitiveRem;rw [two_dir _ _ (sf.of_le (by exact_mod_cast (show 2≤r+2 by omega)))];rfl
  have U:ContDiff ℝ r (fun v:PrimArgs E×E=>v.1.1):=contDiff_fst.comp contDiff_fst
  have V:ContDiff ℝ r (fun v:PrimArgs E×E=>v.1.2.1):=contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have K:ContDiff ℝ r (fun v:PrimArgs E×E=>v.1.2.2):=contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  rw [eq]
  apply ContDiff.sub (s.comp (contDiff_snd.add ((U.add V).add K)))
  apply ContDiff.add
  · exact (s.comp contDiff_snd).add (((s1.of_le (by exact_mod_cast (show r≤r+1 by omega))).comp contDiff_snd).clm_apply (U.add V))
  · exact (((s2.comp contDiff_snd).clm_apply U).clm_apply U).div_const _

private theorem spatial_primitive {Θ:Type*}[NormedAddCommGroup Θ][NormedSpace ℝ Θ]
    (θ:Θ){F:Θ×E→ℝ}(sm:ContDiff ℝ 2 F)(u s k z:E):
    primitiveRem u s k (fun v=>F (θ,v)) z=primitiveRem ((0:Θ),u) (0,s) (0,k) F (θ,z):=by
  have sF:ContDiff ℝ 2 (fun y=>F (θ,y)):=sm.comp (contDiff_const.prodMk contDiff_id)
  have l:=native_amplitude_remainder sF z u s k 0
  have r:=native_amplitude_remainder sm (θ,z) ((0:Θ),u) (0,s) (0,k) 0
  simp only [add_zero] at l r
  rw [←l,←r]
  simp only [polynomialRowPath,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]

variable [MeasurableSpace Ω][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
theorem pair_residual_meas (m:Marks Ω E)(me:MeasMarks m)(a b:Bool){f:E→ℝ}(sf:ContDiff ℝ 4 f)(o:E):
    Measurable (fun w:Ω×Ω=>m.R a w.1 (m.R b w.2 f) o):=by
  let Θ:=PrimArgs E
  let arg:=fun (b:Bool)(x:Ω)=>(m.u b x,m.s b x,m.k b x)
  have mr(b):Measurable (arg b):=(me.u _).prodMk ((me.s _).prodMk (me.k _))
  have sc:ContDiff ℝ 2 (markCore f):=markCore_smooth sf
  have mc:Measurable (markCore (markCore f)):=(markCore_smooth (r:=0) sc).continuous.measurable
  let row:=fun w:Ω×Ω=>(((((0:Θ),m.u a w.1),((0:Θ),m.s a w.1),((0:Θ),m.k a w.1)) : PrimArgs (Θ×E)),(arg b w.2,o))
  have me':Measurable row:=by
    apply Measurable.prodMk
    · exact (measurable_const.prodMk ((me.u a).comp measurable_fst)).prodMk
        ((measurable_const.prodMk ((me.s a).comp measurable_fst)).prodMk (measurable_const.prodMk ((me.k a).comp measurable_fst)))
    · exact ((mr b).comp measurable_snd).prodMk measurable_const
  convert mc.comp me' using 1
  funext w
  exact spatial_primitive (arg b w.2) sc (m.u a w.1) (m.s a w.1) (m.k a w.1) o

theorem pair_residual_integrable (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)(me:MeasMarks m)
    (ij:∀a,Integrable (m.J a) μ)(a b:Bool){f:E→ℝ}{H:ℝ}(hp:0≤H)(sf:jetBound 6 H f)(o:E):
    Integrable (fun w:Ω×Ω=>m.R a w.1 (m.R b w.2 f) o) (μ.prod μ):=by
  apply ((ij a).mul_prod (ij b)).const_mul H |>.mono' ((pair_residual_meas m me a b (sf.1.of_le (by decide)) o).aestronglyMeasurable)
  filter_upwards with w
  have sub:jetBound 3 (H*m.J b w.2) (m.R b w.2 f):=jet_primitive (i:=3) hp _ _ _ sf
  have q:=jet_value (jet_primitive (i:=0) (mul_nonneg hp (m.Jp b _)) (m.u a w.1) (m.s a w.1) (m.k a w.1) sub) o
  rw [Real.norm_eq_abs]
  exact q.trans_eq (by change H*m.J b w.2*m.J a w.1=H*(m.J a w.1*m.J b w.2);ring)

theorem single_residual_integrable (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)(me:MeasMarks m)(iJ:∀a,Integrable (m.J a) μ)
    (a:Bool){f:E→ℝ}{H:ℝ}(hp:0≤H)(sf:jetBound 3 H f)(o:E):Integrable (fun x=>m.R a x f o) μ:=by
  apply ((iJ a).const_mul H).mono' (((primitive_joint me a (sf.1.of_le (by decide))).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact ae_of_all μ (fun x=>jet_value (jet_primitive (i:=0) hp (m.u a x) (m.s a x) (m.k a x) sf) o)

/-- The signed double kernel is the signed integral over two independent
rows. Each term is a genuine integrable function of the complete native
marks, even when neither marked row has a density. -/
theorem retained_pair_integral [FiniteDimensional ℝ E] (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)(me:MeasMarks m)
    (iJ:∀a,Integrable (m.J a) μ){f:E→ℝ}{H:ℝ}(hp:0≤H)(sf:jetBound 6 H f)(o:E):
    retainedIntegral μ m 2 f o=
      ∫w:Ω×Ω,fourDiff (fun a b x y=>m.R a x (m.R b y f) o) w.1 w.2 ∂μ.prod μ:=by
  have I(a b):=pair_residual_integrable μ m me iJ a b hp sf o
  let P:=fun (a b:Bool)(w:Ω×Ω)=>m.R a w.1 (m.R b w.2 f) o
  have D:Integrable (fun w:Ω×Ω=>fourDiff (fun a b x y=>m.R a x (m.R b y f) o) w.1 w.2) (μ.prod μ):=
    (((I true true).sub (I false true)).sub (I true false)).add (I false false)
  rw [integral_prod_symm _ D]
  apply integral_congr_ae;filter_upwards with y
  apply integral_congr_ae;filter_upwards with x
  have smoothR (b:Bool):ContDiff ℝ 2 (m.R b y f):=primitive_smooth (i:=2) _ _ _ (sf.1.of_le (by decide))
  have sub(a):m.R a x (m.diffR y f)=fun z=>m.R a x (m.R true y f) z-m.R a x (m.R false y f) z:=by
    exact split_primitive _ _ _ (smoothR true) (smoothR false)
  change m.R true x (m.diffR y f) o-m.R false x (m.diffR y f) o=_
  rw [sub,sub];unfold fourDiff;ring
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.retained_pair_integral
