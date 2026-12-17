import RawFactorWick
import RawNativeQuartic
import PopulationMatchedRows
open MeasureTheory ProbabilityTheory Finset Real Set Filter Matrix
open scoped BigOperators ContDiff Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OperatorCylinder RowCoefficient CubeDensityChart EmpiricalCalibration
def costPart {p r}(A:Mat p)(t:ℝ)(tag:Fin r→Bool)(m:(Fin r→Fin p)→ℝ):ℝ:=
  ∑j,m j*evalWord (gaussianBoundary A (EmpiricalCube.cube t)) (List.ofFn (make tag j)) 0
def wickEntry {p}(R:Entries p)(j:Fin 4→Fin p):ℝ:=
  R (j 0) (j 1)*R (j 2) (j 3)+R (j 0) (j 2)*R (j 1) (j 3)+R (j 0) (j 3)*R (j 1) (j 2)

theorem ref_quartic_full {p}[NeZero p](A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){t:ℝ}(tp:0<t)(G:Params p→ℝ)
    (sf:ContDiff ℝ 4 G)(eq:G=ᶠ[𝓝 0]gaussianBoundary A (EmpiricalCube.cube t)):
    let R:Entries p:=A*A.transpose
    Integrable (fun g:Vec p=>quarticOp (rowU (A.mulVec g)) (rowV (fun _=>1)) G 0) (Occupancy.gaussianColumn p) ∧
    (∫g:Vec p,quarticOp (rowU (A.mulVec g)) (rowV (fun _=>1)) G 0 ∂Occupancy.gaussianColumn p)=
      costPart A t ![false,false,false,false] (wickEntry R)/24+
      (costPart A t ![false,false,true] (fun j=>R (j 0) (j 1))+
       costPart A t ![false,true,false] (fun j=>R (j 0) (j 2))+
       costPart A t ![true,false,false] (fun j=>R (j 1) (j 2)))/6+
      costPart A t ![true,true] (fun _=>1)/2:=by
  intro R
  let μ:=Occupancy.gaussianColumn p
  let C{r:ℕ}(tag:Fin r→Bool)(x:Vec p):=rowDerivative tag G 0 (A.mulVec x) (fun _=>1)
  let V{r:ℕ}(tag:Fin r→Bool)(j:Fin r→Fin p)(x:Vec p):=directionalValue tag (A.mulVec x) (fun _=>1) j
  have part{r:ℕ}(tag:Fin r→Bool)(hs:r≤4)(m:(Fin r→Fin p)→ℝ)
      (hv:∀j,Integrable (V tag j) μ ∧ (∫x,V tag j x ∂μ)=m j):
      Integrable (C tag) μ ∧ (∫x,C tag x ∂μ)=costPart A t tag m:=by
    constructor
    · simp only [C,rowDerivative,directions_expanded]
      exact integrable_finset_sum _ (fun j _=>(hv j).1.mul_const _)
    · have e:=integrated_directions μ tag G 0 A.mulVec (fun _=>fun _=>1) (fun j=>(hv j).1)
      apply e.trans;unfold costPart;apply sum_congr rfl;intro j _
      have deriv:=genuine_coordinate_mark tag j A H iv dh tp G (sf.of_le (by exact_mod_cast hs)) eq
      have nn:=true_raw_mark A H iv dh tp (List.ofFn (make tag j)) 0 (by simp)
      change (∫x,V tag j x ∂μ)*_=_
      rw [(hv j).2,deriv];exact congrArg (m j*·) nn.symm
  have four:=part ![false,false,false,false] (by decide) (wickEntry R) (by
    intro j;have h:=wick_four_factors_integrable (A (j 0)) (A (j 1)) (A (j 2)) (A (j 3))
    have e:V ![false,false,false,false] j=fun x=>A.mulVec x (j 0)*A.mulVec x (j 1)*A.mulVec x (j 2)*A.mulVec x (j 3):=by
      funext x;simp [V,directionalValue,Fin.prod_univ_succ,rowValue,mul_assoc]
    rw [e];exact ⟨h.1,wick_correlated_four A _ _ _ _⟩)
  have pair(a b:Fin p):Integrable (fun x=>A.mulVec x a*A.mulVec x b) μ ∧
      (∫x,A.mulVec x a*A.mulVec x b ∂μ)=R a b:=by
    have h:=gaussian_linear_moments (A a) (A b)
    simpa [μ,gaussLin,Occupancy.aff,R,Matrix.mul_apply,Matrix.mulVec,dotProduct] using And.intro h.2.1 h.2.2.2
  have ab:=part ![false,false,true] (by decide) (fun j=>R (j 0) (j 1)) (fun j=>by
    have e:V ![false,false,true] j=fun x=>A.mulVec x (j 0)*A.mulVec x (j 1):=by funext x;simp [V,directionalValue,rowValue,Fin.prod_univ_succ]
    rw [e];exact pair _ _)
  have ac:=part ![false,true,false] (by decide) (fun j=>R (j 0) (j 2)) (fun j=>by
    have e:V ![false,true,false] j=fun x=>A.mulVec x (j 0)*A.mulVec x (j 2):=by funext x;simp [V,directionalValue,rowValue,Fin.prod_univ_succ]
    rw [e];exact pair _ _)
  have bc:=part ![true,false,false] (by decide) (fun j=>R (j 1) (j 2)) (fun j=>by
    have e:V ![true,false,false] j=fun x=>A.mulVec x (j 1)*A.mulVec x (j 2):=by funext x;simp [V,directionalValue,rowValue,Fin.prod_univ_succ]
    rw [e];exact pair _ _)
  have uu:=part ![true,true] (by decide) (fun _=>1) (fun j=>by
    have e:V ![true,true] j=fun _=>1:=by funext x;simp [V,directionalValue,rowValue,Fin.prod_univ_succ]
    rw [e];exact ⟨integrable_const _,by simp [μ]⟩)
  simp_rw [rawQuartic_as_directions G sf]
  suffices ineq: Integrable _ _ ∧ _ from ineq
  change Integrable _ _ ∧ (∫x,C ![false,false,false,false] x/24+(C ![false,false,true] x+C ![false,true,false] x+C ![true,false,false] x)/6+C ![true,true] x/2 ∂μ)=_
  have mi:Integrable (fun x=>C ![false,false,true] x+C ![false,true,false] x+C ![true,false,false] x) μ:=(ab.1.add ac.1).add bc.1
  have l:Integrable (fun x=>C ![false,false,false,false] x/24+(C ![false,false,true] x+C ![false,true,false] x+C ![true,false,false] x)/6) μ:=(four.1.div_const _).add (mi.div_const _)
  refine ⟨l.add (uu.1.div_const _),?_⟩
  rw [integral_add l (uu.1.div_const _),integral_add (four.1.div_const _) (mi.div_const _)]
  simp_rw [integral_div]
  rw [integral_add (show Integrable (fun x=>C ![false,false,true] x+C ![false,true,false] x) μ from ab.1.add ac.1) bc.1,
    integral_add ab.1 ac.1,four.2,ab.2,ac.2,bc.2,uu.2]

theorem expected_ref_quartic {p}[NeZero p](A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){t:ℝ}(tp:0<t)(G:Params p→ℝ)
    (sf:ContDiff ℝ 4 G)(eq:G=ᶠ[𝓝 0]gaussianBoundary A (EmpiricalCube.cube t)):
    let R:Entries p:=A*A.transpose
    (∫g:Vec p,quarticOp (rowU (A.mulVec g)) (rowV (fun _=>1)) G 0 ∂Occupancy.gaussianColumn p)=
      costPart A t ![false,false,false,false] (wickEntry R)/24+
      (costPart A t ![false,false,true] (fun j=>R (j 0) (j 1))+
       costPart A t ![false,true,false] (fun j=>R (j 0) (j 2))+
       costPart A t ![true,false,false] (fun j=>R (j 1) (j 2)))/6+
      costPart A t ![true,true] (fun _=>1)/2:=
  (ref_quartic_full A H iv dh tp G sf eq).2

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.expected_ref_quartic
