import PopulationMatchedRows
import EmpiricalTruncation
open MeasureTheory Set Finset Real ProbabilityTheory
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification ProjectedSandwich ShiftedInversion

theorem normal_third : Integrable (fun t:ℝ=>|t|^3) PositiveScalar.normalRef ∧
    (∫t:ℝ,|t|^3 ∂PositiveScalar.normalRef)≤4 :=by
  have four:=PositiveScalar.normal_moment_24.2
  have i4:Integrable (fun t:ℝ=>t^4) PositiveScalar.normalRef:=Integrable.of_integral_ne_zero (four.trans_ne (by norm_num))
  have i:= (integrable_const (μ:=PositiveScalar.normalRef) (1:ℝ)).add i4
  have b(t:ℝ):|t|^3≤1+t^4:=by
    have t4:|t|^4=t^4 :=by simpa using (Even.pow_abs (by decide:Even 4) t)
    by_cases big:1≤|t|
    · linarith only [pow_le_pow_right₀ big (by decide:3≤4),t4]
    · linarith only [pow_le_one₀ (abs_nonneg _) (le_of_not_ge big) (n:=3),pow_nonneg (abs_nonneg t) 4,t4]
  have ip:Integrable (fun t:ℝ=>|t|^3) PositiveScalar.normalRef:=i.mono' (measurable_id.abs.pow_const (3:ℕ)).aestronglyMeasurable
    (ae_of_all _ fun t=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg t) 3)] using b t)
  refine ⟨ip,(integral_mono ip i b).trans ?_⟩
  norm_num [integral_add (integrable_const (1:ℝ)) i4,four]

private theorem base_uniform {p:ℕ} [NeZero p] :
    Integrable (fun x:Vec p=>‖x‖^3) (freq p) ∧ (∫x:Vec p,‖x‖^3 ∂freq p)≤(p:ℝ)*4 :=by
  let P:RowLaw p:=⟨freq p,inferInstance⟩
  apply EmpiricalOrdinary.sup_third P
  intro j
  have mp:MeasurePreserving (fun x:Vec p=>x j) (freq p) PositiveScalar.normalRef:=PositiveScalar.eval_preserve _ j
  have me:Measurable (fun t:ℝ=>|t|^3):=by fun_prop
  have int:Integrable (fun x:Vec p=>|x j|^3) (freq p):=(mp.integrable_comp me.aestronglyMeasurable).2 normal_third.1
  have eq:(∫x:Vec p,|x j|^3 ∂freq p)=∫t:ℝ,|t|^3 ∂PositiveScalar.normalRef:=by rw [←mp.map_eq,integral_map mp.measurable.aemeasurable me.aestronglyMeasurable]
  change Integrable (fun x:Vec p=>|x j|^(3:ℝ)) (freq p) ∧ (∫x:Vec p,|x j|^(3:ℝ) ∂freq p)≤4
  simpa only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using And.intro int (eq.trans_le normal_third.2)

/-- Uniform radial third moment for an arbitrary Gaussian Gram factor, with
only a bound on its marginal variances. -/
theorem gaussian_third_uniform {p:ℕ} [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ) {K:ℝ}
    (diag:∀i,(A*A.transpose) i i≤K) :
    Integrable (fun z:Vec p=>‖A.mulVec z‖^3) (freq p) ∧
    (∫z:Vec p,‖A.mulVec z‖^3 ∂freq p)≤((p:ℝ)*sqrt K)^3*(p*4) :=by
  let L:ℝ:=(p:ℝ)*sqrt K
  have pos:0≤L:=by dsimp only [L];positivity
  have ent(i j:Fin p):|A i j|≤sqrt K:=by
    have row:(∑j,A i j^2)≤K:=by simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two] using diag i
    have s:A i j^2≤K:=(Finset.single_le_sum (f:=fun j=>A i j^2) (fun j _=>sq_nonneg _) (Finset.mem_univ j)).trans row
    calc |A i j|=sqrt (A i j^2):=(Real.sqrt_sq_eq_abs _).symm
         _ ≤ sqrt K:=Real.sqrt_le_sqrt s
  have point (z:Vec p):‖A.mulVec z‖≤L*‖z‖:=by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg pos (norm_nonneg z))).2
    intro i
    change |∑j,A i j*z j|≤_
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc ∑j,|A i j*z j|≤∑ j:Fin p,sqrt K*‖z‖:=Finset.sum_le_sum (fun j _=>by
          rw [abs_mul];exact mul_le_mul (ent i j) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j) (abs_nonneg _) (sqrt_nonneg _))
         _ = L*‖z‖:=by simp [L];ring
  have big:Integrable (fun z:Vec p=>L^3*‖z‖^3) (freq p):=base_uniform.1.const_mul _
  have b(z:Vec p):‖A.mulVec z‖^3≤L^3*‖z‖^3:=by rw [←mul_pow];exact pow_le_pow_left₀ (norm_nonneg _) (point z) _
  have me:Measurable A.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  have ip:Integrable (fun z:Vec p=>‖A.mulVec z‖^3) (freq p):=big.mono' (me.norm.pow_const (3:ℕ)).aestronglyMeasurable
    (ae_of_all _ fun z=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)] using b z)
  refine ⟨ip,(integral_mono ip big b).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left base_uniform.2 (pow_nonneg pos _)
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.gaussian_third_uniform
