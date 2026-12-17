import SelfNormalized.Section818ScatterMGRow
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n:ℕ} {ν:ProbabilityMeasure ℝ} {A B D L σ t r:ℝ}

theorem scatter_product (wt:weightClass ν B) (bn:0≤B)
    (d:Vec n) {R:ℝ} (sz:∀i,|t*d i|≤R ∧ |r*d i^2|≤R):
    (∫w,exp (t*U d w + r*V d w) ∂sample ν n) ≤
    exp (t^2/2*(∑i,d i^2)+r*((∑i,d i^2)-1)+
      linearFee B R*(|t|^3*(∑i,|d i|^3))+
      crossFee B R*(|t| *|r| *(∑i,|d i|^3))+
      squareFee B R*(r^2*(∑i,d i^4))) := by
  let f:=fun i (x:ℝ)=>exp ((t*d i)*x+(r*d i^2)*x^2)
  have eq(w:Vec n):exp (t*U d w+r*V d w)=exp (-r)*∏i,f i (w i):=by
    unfold U V f
    rw [←exp_sum,←exp_add,sum_add_distrib]
    simp_rw [mul_assoc,mul_pow,←mul_sum]
    congr 1;ring
  let ms:∀_:Fin n,MeasureSpace ℝ:=fun _=>⟨(ν:Measure ℝ)⟩
  have fac:(∫w,∏i,f i (w i) ∂sample ν n)=∏i,factor ν (t*d i) (r*d i^2):=
    @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>ℝ) f ms
      (fun _=>inferInstanceAs (SigmaFinite (ν:Measure ℝ)))
  simp_rw [eq];rw [integral_const_mul,fac]
  have fn(i:Fin n):0≤factor ν (t*d i) (r*d i^2):=integral_nonneg (fun _=>exp_nonneg _)
  refine (mul_le_mul_of_nonneg_left (prod_le_prod (s:=univ) (fun i _=>fn i)
    (fun i _=>exp_row wt bn (sz i).1 (sz i).2)) (exp_nonneg _)).trans_eq ?_
  rw [←exp_sum,←exp_add]
  have ee (i:Fin n):
      (t*d i)^2/2+r*d i^2+linearFee B R*|t*d i|^3+
      crossFee B R*|t*d i| *|r*d i^2| + squareFee B R*(r*d i^2)^2=
      t^2/2*d i^2+r*d i^2+linearFee B R*(|t|^3*|d i|^3)+
      crossFee B R*(|t| *|r| *|d i|^3)+squareFee B R*(r^2*d i^4):=by
    rw [abs_mul,abs_mul,abs_pow];ring
  simp_rw [ee,sum_add_distrib,←mul_sum]
  congr 1;ring

end OrdinaryWildThreeHalves.EvenFit.Scatter
