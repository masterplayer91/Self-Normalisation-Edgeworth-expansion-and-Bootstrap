import ShiftedCubeDensity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
open MeasureTheory Real Metric Set Filter Finset
open scoped ContDiff Topology BigOperators Pointwise
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Specification Experiments
abbrev Angle (p:ℕ):=sphere (0:Vec p) 1
abbrev Rad:=Ioi (0:ℝ)

theorem full_radial {p:ℕ}[NeZero p](f:Vec p→ℝ):
    (∫x,f x) =
      ∫u:Angle p×Rad, f ((u.2.1) • u.1.1) ∂(volume:Measure (Vec p)).toSphere.prod (Measure.volumeIoiPow (p-1)):=by
  let e:=homeomorphUnitSphereProd (Vec p)
  let μ:Measure (Vec p):=volume
  have dim:Module.finrank ℝ (Vec p)=p:=by simp
  let g:=fun u:Angle p×Rad=>f (e.symm u).1
  have h:=μ.measurePreserving_homeomorphUnitSphereProd.integral_comp e.measurableEmbedding g
  rw [dim] at h
  have fg(x:({0}ᶜ:Set (Vec p))):g (e x)=f x.1:=by dsimp only [g];rw [e.symm_apply_apply]
  change (∫x:({0}ᶜ:Set (Vec p)),g (e x) ∂μ.comap Subtype.val)=_ at h
  simp_rw [fg] at h
  rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton] at h
  exact h

theorem full_radial_integrable {p:ℕ}[NeZero p](f:Vec p→ℝ)(fm:Measurable f)(fi:Integrable f):
    Integrable (fun u:Angle p×Rad=>f (u.2.1 • u.1.1)) ((volume:Measure (Vec p)).toSphere.prod (Measure.volumeIoiPow (p-1))):=by
  let e:=homeomorphUnitSphereProd (Vec p)
  let μ:Measure (Vec p):=volume
  have dim:Module.finrank ℝ (Vec p)=p:=by simp
  let g:=fun u:Angle p×Rad=>f (e.symm u).1
  have mg:Measurable g:=fm.comp (measurable_subtype_coe.comp e.symm.measurable)
  have h:= μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp mg.aestronglyMeasurable
  rw [dim] at h
  change Integrable g _
  apply h.mp
  have fg:g ∘ e=fun x:({0}ᶜ:Set (Vec p))=>f x.1:=by funext x;dsimp only [Function.comp_apply,g];rw [e.symm_apply_apply]
  rw [fg]
  have t:IntegrableOn f ({0}ᶜ:Set (Vec p)) μ:=fi.integrableOn
  exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp t

/-- One-dimensional change to a fixed radial interval for arbitrary angular
cutoff, including the radial Jacobian for dimension p+1. -/
theorem endpoint_ray (p:ℕ)(R:ℝ)(rp:0<R)(f:ℝ→ℝ):
    (∫u:Rad,if u.1≤R then f u.1 else 0 ∂Measure.volumeIoiPow p)=
      ∫t in Ioc (0:ℝ) 1,R^(p+1)*t^p*f (R*t):=by
  let t:=fun u:Rad=>if u.1≤R then f u.1 else 0
  change (∫u:Rad,t u ∂Measure.volumeIoiPow p)=_
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _ |>.real_toNNReal)]
  change (∫u:Rad,Real.toNNReal (u.1^p) • (if u.1≤R then f u.1 else 0) ∂Measure.comap Subtype.val volume)=_
  rw [integral_subtype_comap measurableSet_Ioi (fun x:ℝ=>Real.toNNReal (x^p) • (if x≤R then f x else 0))]
  have eq:(∫u in Ioi (0:ℝ),Real.toNNReal (u^p) • (if u≤R then f u else 0))=∫u in Ioc 0 R,u^p*f u:=by
    have f1:(fun u:ℝ=>if u≤R then u^p*f u else 0)=(Iic R).indicator (fun u=>u^p*f u):=rfl
    calc _=∫u in Ioi (0:ℝ),if u≤R then u^p*f u else 0:=by
           apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
           simp only [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hx.le _),smul_eq_mul];by_cases h:x≤R <;> simp [h]
         _=_:=by rw [f1,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioi]
  rw [eq]
  have scale:=intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (fun r:ℝ=>r^p*f r) R
  simp only [mul_zero,mul_one,smul_eq_mul,intervalIntegral.integral_of_le rp.le,intervalIntegral.integral_of_le zero_le_one] at scale
  rw [←scale,←integral_const_mul]
  apply integral_congr_ae;filter_upwards with x;rw [mul_pow,pow_succ];ring
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.endpoint_ray
