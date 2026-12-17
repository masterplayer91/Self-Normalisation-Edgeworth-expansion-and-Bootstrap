import ParameterCoverageChart
import FittedNormalization
open Set
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
variable {E Θ V:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup Θ][NormedSpace ℝ Θ][NormedAddCommGroup V][NormedSpace ℝ V]
theorem joint_section {r:ℕ}(g:E×Θ→V)(sm:ContDiff ℝ r g)(L:ℝ≥0)(lip:LipschitzWith L g)(M R:ℝ)
    (bnd:∀x,‖g x‖≤M)(cut:∀x,R<‖x‖→g x=0)(t:Θ):
    let f:=fun x:E=>g (x,t)
    ContDiff ℝ r f ∧ LipschitzWith L f ∧ (∀x,‖f x‖≤M) ∧ (∀x,R<‖x‖→f x=0):=by
  intro f
  have li:LipschitzWith 1 (fun x:E=>(x,t)):=LipschitzWith.of_dist_le_mul (fun x y=>by simp [Prod.dist_eq,dist_nonneg])
  refine ⟨sm.comp (contDiff_id.prodMk contDiff_const),by simpa using lip.comp li,fun _=>bnd _,?_⟩
  intro x xb;apply cut;exact xb.trans_le (le_max_left _ _)
theorem scaled_output (g:E→V)(r:ℕ)(gd:ContDiff ℝ r g)(L:ℝ≥0)(gl:LipschitzWith L g)
    (M R c:ℝ)(cp:0<c)(gb:∀x,‖g x‖≤M)(gc:∀x,R<‖x‖→g x=0):
    let f:=fun x:E=>c • g (c⁻¹ • x)
    ContDiff ℝ r f ∧ LipschitzWith L f ∧ (∀x,‖f x‖≤c*M) ∧
    (∀x,c*R<‖x‖→f x=0) ∧ ∀y,f (c • y)=c • g y:=by
  intro f;have nz:=cp.ne'
  refine ⟨contDiff_const.smul (gd.comp (contDiff_const.smul contDiff_id)),?_,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul;intro x y
    have h:=gl.dist_le_mul (c⁻¹ • x) (c⁻¹ • y)
    simp only [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr cp)] at h
    change dist (c • _) (c • _)≤_
    rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos cp]
    exact (mul_le_mul_of_nonneg_left h cp.le).trans_eq (by field_simp)
  · intro x;change ‖c • _‖≤_;rw [norm_smul,Real.norm_eq_abs,abs_of_pos cp];exact mul_le_mul_of_nonneg_left (gb _) cp.le
  · intro x xr;change c • g (c⁻¹ • x)=0;rw [gc,smul_zero]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr cp),←div_eq_inv_mul,lt_div_iff₀ cp,mul_comm];exact xr
  · intro x;simp [f,smul_smul,nz]

end SelfNormalized.EmpiricalOrdinary.AnyBand
