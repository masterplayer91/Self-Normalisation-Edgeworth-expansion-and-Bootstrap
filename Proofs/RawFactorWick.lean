import RawNormalFourth
open MeasureTheory ProbabilityTheory Finset Real Matrix
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification
private abbrev N:=gaussianReal 0 1
private theorem pow_int (k:ℕ):Integrable (fun x:ℝ=>x^k) N:=by
  apply Integrable.mono' (SharpArbitraryMarks.gaussian_real_power (q:=(k:ℝ)) (by positivity)) (by fun_prop)
  filter_upwards with x;simp [Real.rpow_natCast,Real.norm_eq_abs,abs_pow]
private theorem product_int {p}(K:List (Fin p)):Integrable (MomentJets.raw K) (Measure.pi (fun _:Fin p=>N)):=by
  have eq:MomentJets.raw K=(fun x:Vec p=>∏i,x i^(K.count i)):=funext (SharpArbitraryMarks.raw_powers K)
  rw [eq]
  letI:MeasureSpace ℝ:=⟨N⟩
  haveI:IsProbabilityMeasure (volume:Measure ℝ):=inferInstanceAs (IsProbabilityMeasure N)
  exact Integrable.fintype_prod (E:=ℝ) (f:=fun i:Fin p=>fun x:ℝ=>x^(K.count i)) (fun i=>pow_int _)

def product4 {p}(a b c d:Vec p)(i j k l:Fin p):ℝ:=a i*b j*c k*d l
def innerR {p}(a b:Vec p):ℝ:=∑i,a i*b i

theorem wick_four_factors_integrable {p}(a b c d:Vec p):
    Integrable (fun x:Vec p=>(∑i,a i*x i)*(∑j,b j*x j)*(∑k,c k*x k)*(∑l,d l*x l)) (Measure.pi (fun _:Fin p=>N)) ∧
    (∫x:Vec p,(∑i,a i*x i)*(∑j,b j*x j)*(∑k,c k*x k)*(∑l,d l*x l) ∂Measure.pi (fun _:Fin p=>N)) =
      innerR a b*innerR c d+innerR a c*innerR b d+innerR a d*innerR b c:=by
  let μ:=Measure.pi (fun _:Fin p=>N)
  let f:=fun (l k j i:Fin p) (x:Vec p)=>product4 a b c d i j k l*(x i*x j*x k*x l)
  have it(i j k l:Fin p):Integrable (f i j k l) μ:=by
    have q:=product_int [l,k,j,i]
    have q':Integrable (fun x:Vec p=>x l*x k*x j*x i) μ:=by
      convert q using 1;funext x;simp [MomentJets.raw,mul_assoc]
    exact q'.const_mul _
  have e(x:Vec p):(∑i,a i*x i)*(∑j,b j*x j)*(∑k,c k*x k)*(∑l,d l*x l)=∑i,∑j,∑k,∑l,f i j k l x:=by
    simp only [Finset.sum_mul,Finset.mul_sum]
    repeat' (apply sum_congr rfl;intro _ _)
    dsimp only [f,product4];ring
  constructor
  · simp_rw [e];exact integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>integrable_finset_sum _ (fun k _=>integrable_finset_sum _ (fun l _=>it i j k l))))
  · simp_rw [e]
    rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>integrable_finset_sum _ (fun k _=>integrable_finset_sum _ (fun l _=>it i j k l))))]
    simp_rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ (fun k _=>integrable_finset_sum _ (fun l _=>it _ j k l))),
      integral_finset_sum _ (fun k _=>integrable_finset_sum _ (fun l _=>it _ _ k l)),integral_finset_sum _ (fun l _=>it _ _ _ l)]
    have wm(i j k l:Fin p):(∫x:Vec p,x i*x j*x k*x l ∂μ)=(if i=j ∧ k=l then 1 else 0)+(if i=k ∧ j=l then 1 else 0)+(if i=l ∧ j=k then 1 else 0):=iid_normal_four i j k l
    simp only [f,integral_const_mul,wm,mul_add,Finset.sum_add_distrib]
    simp only [mul_ite,mul_one,mul_zero,ite_and]
    simp [product4,innerR,Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
    exact Finset.sum_comm
theorem wick_four_factors {p}(a b c d:Vec p):
    (∫x:Vec p,(∑i,a i*x i)*(∑j,b j*x j)*(∑k,c k*x k)*(∑l,d l*x l) ∂Measure.pi (fun _:Fin p=>N)) =
      innerR a b*innerR c d+innerR a c*innerR b d+innerR a d*innerR b c:=(wick_four_factors_integrable a b c d).2

theorem wick_correlated_four {p}(A:Matrix (Fin p) (Fin p) ℝ)(i j k l:Fin p):
    (∫x:Vec p,A.mulVec x i*A.mulVec x j*A.mulVec x k*A.mulVec x l ∂Measure.pi (fun _:Fin p=>N))=
      (A*A.transpose) i j*(A*A.transpose) k l+(A*A.transpose) i k*(A*A.transpose) j l+
       (A*A.transpose) i l*(A*A.transpose) j k:=wick_four_factors (A i) (A j) (A k) (A l)
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.wick_correlated_four
