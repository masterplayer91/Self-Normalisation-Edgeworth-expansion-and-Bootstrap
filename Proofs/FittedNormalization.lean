import RawFittedContinuation
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
variable {E S:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup S][NormedSpace ℝ S]

/-- Conjugating the full vector fit by a scalar preserves its Lipschitz constant
and its number of derivatives. The deterministic cutoffs scale explicitly. -/
theorem scaled_fit (g:E→E)(r:ℕ)(gd:ContDiff ℝ r g)(L:ℝ≥0)(gl:LipschitzWith L g)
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

def normalized_spatial (c:ℝ)(A:(E×S)→L[ℝ]E):(E×S)→L[ℝ]E:=
  c • A.comp ((c⁻¹ • ContinuousLinearMap.id ℝ E).prodMap (ContinuousLinearMap.id ℝ S))

theorem normalized_spatial_bound (c:ℝ)(cp:0<c)(c1:c≤1)(A:(E×S)→L[ℝ]E)(ap:‖A‖≤1)(e:ℝ)
    (axs:∀z,A (z,0)=e • z):
    let Q:=normalized_spatial c A
    ‖Q‖≤1 ∧ (∀x,Q (x,0)=e • x) ∧ ∀y s,Q (c • y,s)=c • A (y,s):=by
  intro Q
  have pt(x:E)(s:S):Q (x,s)=c • A (c⁻¹ • x,s):=rfl
  have one:1≤c⁻¹:=(one_le_inv₀ cp).mpr c1
  refine ⟨Q.opNorm_le_bound zero_le_one (fun q=>?_),?_,?_⟩
  · rw [←(Prod.mk.eta (p:=q)),pt,norm_smul,Real.norm_eq_abs,abs_of_pos cp]
    have h:‖(c⁻¹ • q.1,q.2)‖≤c⁻¹*‖q‖:=by
      rw [Prod.norm_def,Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr cp)]
      exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr cp.le)) ((le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) one))
    apply (mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans ((mul_le_mul ap h (norm_nonneg _) zero_le_one).trans_eq (one_mul _))) cp.le).trans_eq
    field_simp
  · intro z;rw [pt,axs,smul_smul,smul_smul];congr 1;field_simp
  · intro y s;rw [pt,smul_smul,inv_mul_cancel₀ cp.ne',one_smul]

theorem normalized_map_event [MeasurableSpace E][BorelSpace E]
    {J:Type*}[Fintype J](P:Measure E)(q:J→(E→L[ℝ]ℝ))(u:J→ℝ)(c:ℝ)(cp:0<c)(f g:E→E)
    (fd:Continuous f)(conj:∀y,f (c • y)=c • g y)(a t:E)(A Q:E×S→L[ℝ]E)(s:S)
    (QT:∀y s,Q (c • y,s)=c • A (y,s)):
    (P.map (fun x=>c • x)).real {z|∀j,q j (z+c • t-f (c • a+Q (z+c • t,s)))≤c*u j}=
      P.real {y|∀j,q j (y+t-g (a+A (y+t,s)))≤u j}:=by
  let U:={z|∀j,q j (z+c • t-f (c • a+Q (z+c • t,s)))≤c*u j}
  have um:MeasurableSet U:=by
    dsimp only [U];rw [setOf_forall];apply MeasurableSet.iInter;intro j
    apply measurableSet_le _ measurable_const
    apply Continuous.measurable;fun_prop
  rw [measureReal_def,Measure.map_apply (by fun_prop:Measurable (fun x:E=>c • x)) um]
  congr 2;ext y;change (∀j,q j (c • y+c • t-f (c • a+Q (c • y+c • t,s)))≤c*u j)↔_
  rw [←smul_add,QT,←smul_add,conj,←smul_sub];simp [cp]
end SelfNormalized.EmpiricalOrdinary.AnyBand
