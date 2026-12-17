import RawCoordinateDirections
open MeasureTheory ProbabilityTheory Finset Real Set Filter
open scoped BigOperators Topology ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OperatorCylinder EmpiricalCalibration CubeDensityChart GrowingGaussian RowCoefficient
def weightedLabels {p r}(tag:Fin r→Bool)(j:Fin r→Fin p):List (Fin p):=
  (List.ofFn (fun i=>if tag i then [j i,j i] else [j i])).flatten

theorem true_monomial {p r}(tag:Fin r→Bool)(j:Fin r→Fin p)(x:Vec p):
    directionalValue tag x (fun a=>x a^2) j=MomentJets.raw (weightedLabels tag j) x:=by
  simp only [MomentJets.raw,weightedLabels,List.map_flatten,List.map_ofFn,Function.comp_def,List.prod_flatten,List.prod_ofFn,List.map_map]
  unfold directionalValue
  rw [←List.prod_ofFn]
  apply congrArg List.prod
  rw [List.ofFn_eq_map]
  congr 1;funext i
  cases c:tag i <;> simp [rowValue,c,pow_two]

private theorem finite_direction_eq {p}(f:Params p→ℝ)(w:List (Slot p))(sf:ContDiff ℝ w.length f)(z:Params p):
    evalWord f w z=wordD (w.map basisDir) f z:=by
  induction w generalizing z with
  | nil=>rfl
  | cons i w ih=>
    have sg:ContDiff ℝ 1 (wordD (w.map basisDir) f):=word_smooth _ (sf.of_le (by exact_mod_cast (show 1+(w.map basisDir).length≤(i::w).length by simp;omega)))
    have e:evalWord f w=wordD (w.map basisDir) f:=funext (ih (sf.of_le (by simp)))
    change partialSlot i (evalWord f w) z=_
    rw [e]
    let F:=wordD (w.map basisDir) f
    have d:HasFDerivAt F (fderiv ℝ F z) (move z i 0):=by simpa [move] using (sg.differentiable le_rfl z).hasFDerivAt
    simpa only [partialSlot,update_move,Function.comp_apply,List.map_cons,wordD,ddir] using (d.comp_hasDerivAt 0 (move_diff z i 0)).deriv

theorem genuine_coordinate_mark {p r}(tag:Fin r→Bool)(j:Fin r→Fin p)(A H:Mat p)[NeZero p]
    (iv:H*(A*A.transpose)=1)(dh:0<H.det){t:ℝ}(tp:0<t)(G:Params p→ℝ)
    (sf:ContDiff ℝ r G)(eq:G=ᶠ[𝓝 0]gaussianBoundary A (EmpiricalCube.cube t)):
    directionalMark tag G 0 j=rawGaussianMark (List.ofFn (make tag j)) ((H,t),0):=by
  let w:=List.ofFn (make tag j)
  obtain ⟨U,inc,op,h0⟩:=mem_nhds_iff.mp eq
  have eg:=derivative_germ op (F:=G) (G:=gaussianBoundary A (EmpiricalCube.cube t)) (fun z h=>inc h) w h0
  have lg:w.length=r:=by simp [w]
  have lg':(w.map basisDir).length=r:=by simp [lg]
  have sw:ContDiff ℝ w.length G:=by rwa [lg]
  have sw':ContDiff ℝ (w.map basisDir).length G:=by rwa [lg']
  rw [finite_direction_eq G w sw 0,word_eval _ sw' 0] at eg
  have tr:=true_raw_mark A H iv dh tp w 0 (by simp)
  have h:iteratedFDeriv ℝ (List.map basisDir w).length G (0:Params p) (wordv (w.map basisDir))=directionalMark tag G 0 j:=by
    unfold directionalMark wordv;dsimp only [w]
    rw [List.map_ofFn]
    let vec:=basisDir ∘ make tag j
    have S:(⟨(List.ofFn vec).length,(List.ofFn vec).get⟩:Σn,Fin n→Params p)=⟨r,vec⟩:=
      Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i=>List.get_ofFn vec i)
    exact congrArg (fun q:Σn,Fin n→Params p=>(iteratedFDeriv ℝ q.1 G 0) q.2) S
  exact h.symm.trans (eg.trans tr)

theorem native_moment_mark {p r}(tag:Fin r→Bool)(P:RowLaw p){M:ℝ}(m:momentBound P 6 M)
    (A H:Mat p)[NeZero p](iv:H*(A*A.transpose)=1)(dh:0<H.det){t:ℝ}(tp:0<t)(G:Params p→ℝ)
    (sf:ContDiff ℝ r G)(eq:G=ᶠ[𝓝 0]gaussianBoundary A (EmpiricalCube.cube t))(len:∀j:Fin r→Fin p,(weightedLabels tag j).length≤6):
    (∫x:Vec p,iteratedFDeriv ℝ r G 0 (fun i=>rowDir x (fun k=>x k^2) (tag i)) ∂(P:Measure _)) =
      ∑j:Fin r→Fin p,(∫x:Vec p,MomentJets.raw (weightedLabels tag j) x ∂(P:Measure _))*
        rawGaussianMark (List.ofFn (make tag j)) ((H,t),0):=by
  have k(j):Integrable (fun x:Vec p=>directionalValue tag x (fun a=>x a^2) j) (P:Measure _):=by
    simp_rw [true_monomial]
    exact (MomentJets.self_agreement P (D:=6) (by decide) m _ (len j)).1
  have v:=integrated_directions (P:Measure _) tag G 0 (fun x:Vec p=>x) (fun x=>fun a=>x a^2) k
  simpa only [true_monomial,genuine_coordinate_mark tag _ A H iv dh tp G sf eq] using v

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.native_moment_mark
