import RawNativeMarks
open MeasureTheory Finset Set Filter Real
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments EmpiricalCalibration CubeDensityChart OperatorCylinder RowCoefficient
private theorem tuple_word {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]{r}(v:Fin r→E)(f:E→ℝ)(sf:ContDiff ℝ r f)(z:E):
    wordD (List.ofFn v) f z=iteratedFDeriv ℝ r f z v:=by
  rw [word_eval _ (by simpa using sf)]
  have S:(⟨(List.ofFn v).length,(List.ofFn v).get⟩:Σn,Fin n→E)=⟨r,v⟩:=
    Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i=>List.get_ofFn v i)
  exact congrArg (fun q:Σn,Fin n→E=>(iteratedFDeriv ℝ q.1 f z) q.2) S
def rowDerivative {p r}(tag:Fin r→Bool)(f:Params p→ℝ)(z:Params p)(x s:Vec p):ℝ:=
   iteratedFDeriv ℝ r f z (fun i=>rowDir x s (tag i))
def modelPart {p r}(P:RowLaw p)(A:Mat p)(t:ℝ)(tag:Fin r→Bool):ℝ:=
  ∑j:Fin r→Fin p,(∫x:Vec p,MomentJets.raw (weightedLabels tag j) x ∂(P:Measure _))*
    evalWord (gaussianBoundary A (EmpiricalCube.cube t)) (List.ofFn (make tag j)) 0
theorem rawQuartic_as_directions {p}(f:Params p→ℝ)(sf:ContDiff ℝ 4 f)(z:Params p)(x s:Vec p):
    quarticOp (rowU x) (rowV s) f z=
      rowDerivative ![false,false,false,false] f z x s/24+
       (rowDerivative ![false,false,true] f z x s+rowDerivative ![false,true,false] f z x s+
        rowDerivative ![true,false,false] f z x s)/6+rowDerivative ![true,true] f z x s/2:=by
  have w{r:ℕ}(tag:Fin r→Bool)(le:r≤4):rowDerivative tag f z x s=wordD (List.ofFn (fun i=>rowDir x s (tag i))) f z:=
    (tuple_word _ f (sf.of_le (by exact_mod_cast le)) z).symm
  simp only [w _ (by decide : 4≤4),w _ (by decide : 3≤4),w _ (by decide : 2≤4),quarticOp]
  simp [List.ofFn_succ,rowDir]
private theorem weight_integrable {p r}(P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)(tag:Fin r→Bool)
    (len:∀j:Fin r→Fin p,(weightedLabels tag j).length≤6)(G:Params p→ℝ)(z:Params p):
    Integrable (fun x:Vec p=>rowDerivative tag G z x (fun a=>x a^2)) (P:Measure _):=by
  simp_rw [rowDerivative,directions_expanded,true_monomial]
  apply integrable_finset_sum;intro j _
  exact ((MomentJets.self_agreement P (D:=6) (by decide) mom _ (len j)).1).mul_const _

theorem observed_quartic_full {p}[NeZero p](P:RowLaw p){M:ℝ}(m:momentBound P 6 M)
    (A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){t:ℝ}(tp:0<t)(G:Params p→ℝ)
    (sf:ContDiff ℝ 4 G)(eq:G=ᶠ[𝓝 0]gaussianBoundary A (EmpiricalCube.cube t)):
    Integrable (fun x:Vec p=>quarticOp (rowU x) (rowV (fun i=>x i^2)) G 0) (P:Measure _) ∧
    (∫x:Vec p,quarticOp (rowU x) (rowV (fun i=>x i^2)) G 0 ∂(P:Measure _))=
      modelPart P A t ![false,false,false,false]/24+
      (modelPart P A t ![false,false,true]+modelPart P A t ![false,true,false]+modelPart P A t ![true,false,false])/6+
      modelPart P A t ![true,true]/2:=by
  let T{r:ℕ}(b:Fin r→Bool):Vec p→ℝ:=fun x=>rowDerivative b G 0 x (fun i=>x i^2)
  have i{r:ℕ}(b:Fin r→Bool)(len:∀j:Fin r→Fin p,(weightedLabels b j).length≤6):Integrable (T b) (P:Measure _):=weight_integrable P m b len G 0
  have I {r:ℕ}(b:Fin r→Bool)(rv:r≤4)(len:∀j:Fin r→Fin p,(weightedLabels b j).length≤6):
      (∫x,T b x ∂(P:Measure _))=modelPart P A t b:=by
    have use:=native_moment_mark b P m A H iv dh tp G (sf.of_le (by exact_mod_cast rv)) eq len
    unfold modelPart
    apply use.trans;apply sum_congr rfl;intro j _
    rw [show evalWord (gaussianBoundary A (EmpiricalCube.cube t)) (List.ofFn (make b j)) 0=rawGaussianMark _ ((H,t),0) from true_raw_mark A H iv dh tp _ 0 (by simp)]
  have a:=i ![false,false,false,false] (by intro j;simp [weightedLabels,List.ofFn_succ])
  have b:=i ![false,false,true] (by intro j;simp [weightedLabels,List.ofFn_succ])
  have c:=i ![false,true,false] (by intro j;simp [weightedLabels,List.ofFn_succ])
  have d:=i ![true,false,false] (by intro j;simp [weightedLabels,List.ofFn_succ])
  have e:=i ![true,true] (by intro j;simp [weightedLabels,List.ofFn_succ])
  simp_rw [rawQuartic_as_directions G sf]
  suffices ineq: Integrable _ _ ∧ _ from ineq
  change Integrable _ _ ∧ (∫x,T ![false,false,false,false] x/24+(T ![false,false,true] x+T ![false,true,false] x+T ![true,false,false] x)/6+T ![true,true] x/2 ∂(P:Measure _))=_
  have mix:Integrable (fun x=>T ![false,false,true] x+T ![false,true,false] x+T ![true,false,false] x) (P:Measure _):=(b.add c).add d
  have left:Integrable (fun x=>T ![false,false,false,false] x/24+(T ![false,false,true] x+T ![false,true,false] x+T ![true,false,false] x)/6) (P:Measure _):=(a.div_const _).add (mix.div_const _)
  refine ⟨left.add (e.div_const _),?_⟩
  rw [integral_add left (e.div_const _),integral_add (a.div_const _) (mix.div_const _)]
  simp_rw [integral_div]
  rw [integral_add (show Integrable (fun x=>T ![false,false,true] x+T ![false,true,false] x) (P:Measure _) from b.add c) d,integral_add b c]
  repeat' rw [I _ (by decide) (by intro j;simp [weightedLabels,List.ofFn_succ])]

theorem actual_observed_quartic {p}[NeZero p](P:RowLaw p){M:ℝ}(m:momentBound P 6 M)
    (A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){t:ℝ}(tp:0<t)(G:Params p→ℝ)
    (sf:ContDiff ℝ 4 G)(eq:G=ᶠ[𝓝 0]gaussianBoundary A (EmpiricalCube.cube t)):
    (∫x:Vec p,quarticOp (rowU x) (rowV (fun i=>x i^2)) G 0 ∂(P:Measure _))=
      modelPart P A t ![false,false,false,false]/24+
      (modelPart P A t ![false,false,true]+modelPart P A t ![false,true,false]+modelPart P A t ![true,false,false])/6+
      modelPart P A t ![true,true]/2:=
  (observed_quartic_full P m A H iv dh tp G sf eq).2

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.actual_observed_quartic
