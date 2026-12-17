import RawNativeQuartic
import MixedPrimitive
open MeasureTheory Finset Set Real
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OperatorCylinder EmpiricalCalibration RowCoefficient
abbrev CubicLabel (p:ℕ):=(Fin p×Fin p×Fin p) ⊕ ((Fin p×Fin p) ⊕ (Fin p×Fin p))
def labelWord {p}:CubicLabel p→List (Slot p)
 | .inl (i,j,k)=>[.inl i,.inl j,.inl k]
 | .inr (.inl (i,j))=>[.inl i,.inr j]
 | .inr (.inr (i,j))=>[.inr j,.inl i]
def labelValue {p}(x s:Vec p):CubicLabel p→ℝ
 | .inl (i,j,k)=>x i*(x j*x k)/6
 | .inr (.inl (i,j)) | .inr (.inr (i,j))=>x i*s j/2
def labelThird {p}(P:RowLaw p):CubicLabel p→ℝ
 | .inl (i,j,k)=>third P i j k/6
 | .inr (.inl (i,j)) | .inr (.inr (i,j))=>third P j j i/2
def labelDir {p}(q:CubicLabel p):List (Params p):=(labelWord q).map basisDir

private theorem sum_tuple {n p}(f:(Fin (n+1)→Fin p)→ℝ):
    ∑u,f u=∑i,∑v:Fin n→Fin p,f (Fin.cons i v):=by
  rw [←(Fin.consEquiv (fun _:Fin (n+1)=>Fin p)).sum_comp f,Fintype.sum_prod_type];rfl

private theorem tuple_word {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]{r}(v:Fin r→E)(f:E→ℝ)(sf:ContDiff ℝ r f)(z:E):
    wordD (List.ofFn v) f z=iteratedFDeriv ℝ r f z v:=by
  rw [word_eval _ (by simpa using sf)]
  have S:(⟨(List.ofFn v).length,(List.ofFn v).get⟩:Σn,Fin n→E)=⟨r,v⟩:=
    Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i=>List.get_ofFn v i)
  exact congrArg (fun q:Σn,Fin n→E=>(iteratedFDeriv ℝ q.1 f z) q.2) S

/-- True third-order row operator as a finite table of physical numerator/scatter
coefficients. Every label acts on the same function. -/
theorem row_cubic_native {p}(f:Params p→ℝ)(sf:ContDiff ℝ 3 f)(z:Params p)(x s:Vec p):
    cubicOp (rowU x) (rowV s) f z=∑q:CubicLabel p,labelValue x s q*wordD (labelDir q) f z:=by
  have e{r}(tag:Fin r→Bool)(le:r≤3):
    wordD (List.ofFn (fun l=>rowDir x s (tag l))) f z =
    ∑j:Fin r→Fin p,directionalValue tag x s j*wordD (List.ofFn (fun i=>coordinateDir (tag i) (j i))) f z:=by
    have ss:=sf.of_le (by exact_mod_cast le : (r:WithTop ℕ∞)≤3)
    rw [tuple_word _ _ ss,directions_expanded]
    apply sum_congr rfl;intro j _;unfold directionalMark;rw [tuple_word _ _ ss]
  have A:=e ![false,false,false] (by decide);have B:=e ![false,true] (by decide);have C:=e ![true,false] (by decide)
  simp [List.ofFn_succ,rowDir,coordinateDir,directionalValue,Fin.prod_univ_succ,rowValue,sum_tuple] at A B C
  simp only [show (2:Fin 3)=(1:Fin 2).succ by decide,Fin.cons_succ,Fin.cons_one,Fin.cons_zero] at A
  simp only [cubicOp,A,B,C,Fintype.sum_sum_type,Fintype.sum_prod_type,labelValue,labelDir,labelWord,List.map_cons,List.map_nil]
  simp only [add_div,sum_div]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j:Fin p=>s i*x j*wordD [basisDir (.inr i),basisDir (.inl j)] f z/2)]
  congr 1
  · repeat' (apply sum_congr rfl;intro _ _)
    ring
  · congr 1 <;> repeat' (apply sum_congr rfl;intro _ _) <;> ring

variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
theorem word_linear_atoms {α:Type*}[Fintype α](v:List E)(w:α→List E)(c:α→ℝ){f:E→ℝ}{N:ℕ}
    (sf:ContDiff ℝ N f)(le:∀q,v.length+(w q).length≤N)(z:E):
    wordD v (fun x=>∑q,c q*wordD (w q) f x) z=
       ∑q,c q*wordD (v++w q) f z:=by
  induction v generalizing z with
  | nil=>rfl
  | cons i v ih=>
    have he:=funext (ih (fun q=>(Nat.le_succ _).trans (by simpa [Nat.succ_add] using le q)))
    have dr(q:α):DifferentiableAt ℝ (wordD (v++w q) f) z:=(word_smooth (k:=1) _ (sf.of_le (by
      exact_mod_cast (show 1+(v++w q).length≤N by have h:=le q;simp only [List.length_append,List.length_cons] at *;omega)))).differentiable le_rfl z
    change (fderiv ℝ (wordD v _) z) i=_
    rw [he,fderiv_sum (fun q _=>(dr q).const_mul (c q)),ContinuousLinearMap.sum_apply]
    apply sum_congr rfl;intro q _;rw [fderiv_const_mul (dr q)];rfl

private theorem label_len {p}(q:CubicLabel p):(labelDir q).length≤3:=by cases q with
  | inl q=>simp [labelDir,labelWord]
  | inr q=>cases q <;> simp [labelDir,labelWord]

/-- Third/third native row-pair derivative, with its complete ordered signed composition. -/
theorem cubic_square_native {p}(f:Params p→ℝ)(sf:ContDiff ℝ 6 f)(z:Params p)(x s y d:Vec p):
    cubicOp (rowU x) (rowV s) (cubicOp (rowU y) (rowV d) f) z=
     ∑a:CubicLabel p,∑b:CubicLabel p,labelValue x s a*labelValue y d b*wordD (labelDir a++labelDir b) f z:=by
  have inner:ContDiff ℝ 3 (cubicOp (rowU y) (rowV d) f):=by
    have q(w:List (Params p))(len:w.length≤3):ContDiff ℝ 3 (wordD w f):=word_smooth w (sf.of_le (by exact_mod_cast (show 3+w.length≤6 by omega)))
    unfold cubicOp
    apply ContDiff.add _ (((q _ (by simp)).add (q _ (by simp))).div_const _)
    exact (q _ (by simp)).div_const _
  rw [row_cubic_native _ inner]
  have e:=funext (fun u=>row_cubic_native f (sf.of_le (by decide)) u y d)
  apply sum_congr rfl;intro i _
  rw [e,word_linear_atoms (N:=6) _ _ _ sf (fun j=>(Nat.add_le_add (label_len i) (label_len j))),mul_sum]
  apply sum_congr rfl;intro j _;ring
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.cubic_square_native
