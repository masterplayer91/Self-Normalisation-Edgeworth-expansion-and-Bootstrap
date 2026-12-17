import OperatorCoverageChart
import DeepFittedError
import FittedNormalization
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
variable {E S:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup S][NormedSpace ℝ S]

theorem operator_difference [MeasurableSpace E] (D:E→L[ℝ]E)(dn:‖D‖≤1)(e:ℝ)(ep:2*|e|≤1):
    let A:=D.comp (e • (ContinuousLinearMap.fst ℝ E E-ContinuousLinearMap.snd ℝ E E))
    ‖A‖≤1 ∧ (∀z,A (z,0)=e • D z) ∧ ∀y s,A (y+s,s)=e • D y:=by
  intro A
  obtain ⟨bound,ax,eq⟩:=difference_map (E:=E) e ep
  exact ⟨(D.opNorm_comp_le _).trans ((mul_le_mul dn bound (norm_nonneg _) zero_le_one).trans_eq (one_mul _)),
    fun z=>by simp only [A,ContinuousLinearMap.comp_apply,ax,map_smul],fun y s=>by simp only [A,ContinuousLinearMap.comp_apply,eq,map_smul]⟩

theorem operator_residual (g:E→E)(L:ℝ≥0)(gl:LipschitzWith L g)(a:E)(D:E→L[ℝ]E)(dn:‖D‖≤1)(e:ℝ)(ep:|e|≤1):
    LipschitzWith (1+L) (fun x:E=>x-g (a+e • D x)):=by
  let G:=fun x:E=>g (a+D x)
  have bl:LipschitzWith 1 D:=D.lipschitz.weaken (by exact_mod_cast dn)
  have li:LipschitzWith 1 (fun x:E=>a+D x):=LipschitzWith.of_dist_le_mul (fun x y=>by simpa using bl.dist_le_mul x y)
  have lf:LipschitzWith L G:=by simpa only [mul_one] using gl.comp li
  simpa [G] using residual_lipschitz G L lf 0 e ep
theorem operator_constraints {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {J:Type*}(q:J→(E→L[ℝ]ℝ))(u:J→ℝ)(g:E→E)(a t:E)(s:S)(A:E×S→L[ℝ]E)
    (D:E→L[ℝ]E)(e:ℝ)(ax:∀z,A (z,0)=e • D z):
    {y:E|∀j,q j ((y+t)-g (a+A (y+t,s)))≤u j}=
    {y:E|∀j,q j (y-g ((a+A (t,s))+e • D y))≤u j-q j t}:=by
  have add(y:E): a+A (y+t,s)=(a+A (t,s))+e • D y:=by
    rw [←ax,add_assoc,←map_add];simp [add_comm]
  ext y;change (∀j,_)↔(∀j,_)
  simp only [add, map_sub,map_add]
  constructor <;> intro h j <;> have v:=h j <;> linarith

theorem operator_normalized_spatial (c:ℝ)(cp:0<c)(c1:c≤1)(A:(E×S)→L[ℝ]E)(ap:‖A‖≤1)(D:E→L[ℝ]E)(e:ℝ)
    (axs:∀z,A (z,0)=e • D z):
    let Q:=normalized_spatial c A
    ‖Q‖≤1 ∧ (∀x,Q (x,0)=e • D x) ∧ ∀y s,Q (c • y,s)=c • A (y,s):=by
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
  · intro z;rw [pt,axs,map_smul,smul_smul,smul_smul];congr 1;field_simp
  · intro y s;rw [pt,smul_smul,inv_mul_cancel₀ cp.ne',one_smul]

end SelfNormalized.EmpiricalOrdinary.AnyBand
