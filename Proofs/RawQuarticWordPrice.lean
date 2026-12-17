import RawGradeActions
open MeasureTheory Finset Real Set Filter Matrix
open scoped BigOperators Topology Matrix ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OperatorCylinder RowCoefficient CubeDensityChart EmpiricalCalibration GrowingGaussian
private def reorder {p n}(σ:Equiv.Perm (Fin n)):(Fin n→Fin p)≃(Fin n→Fin p) where
  toFun j:=j∘σ
  invFun j:=j∘σ.symm
  left_inv _:=by ext i;simp
  right_inv _:=by ext i;simp

theorem wick_symmetric_price {p}(R:Entries p)(sy:∀i j,R i j=R j i)(J:(Fin 4→Fin p)→ℝ)
    (sym:∀j (σ:Equiv.Perm (Fin 4)),J (j∘σ)=J j):
    ∑j,wickEntry R j*J j =3*(∑j,R (j 0) (j 1)*R (j 2) (j 3)*J j):=by
  let f:=fun (j:Fin 4→Fin p)=>R (j 0) (j 1)*R (j 2) (j 3)*J j
  let s:=Equiv.swap (1:Fin 4) 2;let u:=Equiv.swap (1:Fin 4) 3
  have h(σ:Equiv.Perm (Fin 4)):(∑j,f (j∘σ))=∑j,f j:=(reorder σ).sum_comp f
  have v(j:Fin 4→Fin p): f (j∘s)=R (j 0) (j 2)*R (j 1) (j 3)*J j:=by simp [f,s,sym,Equiv.swap_apply_def]
  have w(j:Fin 4→Fin p): f (j∘u)=R (j 0) (j 3)*R (j 1) (j 2)*J j:=by simp [f,u,sym,Equiv.swap_apply_def,sy (j 2) (j 1)]
  have a:=h s;have b:=h u;simp_rw [v] at a;simp_rw [w] at b
  simp only [wickEntry,add_mul,sum_add_distrib,a,b,f];ring

private def B (p:ℕ)(A:Mat p)(t:ℝ)(w:List (Slot p)):=evalWord (gaussianBoundary A (EmpiricalCube.cube t)) w 0

/-- The three Gaussian Wick pairings in the physical fourth-order numerator charge
give exactly the ordered logarithmic cumulant subtraction, including repeated labels. -/
theorem wick_cube_price {p}(P:RowLaw p)(A:Mat p){κ K:ℝ}(kp:0<κ)(Kp:0<K)(std:standardRows P)(sp:spectralBounds P κ K)
    (fac:A*A.transpose=correl P)(t:ℝ):
    costPart A t ![false,false,false,false] (wickEntry (correl P))=
      3*costPart A t ![false,false,false,false] (fun j=>correl P (j 0) (j 1)*correl P (j 2) (j 3)):=by
  let J:=fun (j:Fin 4→Fin p)=>B p A t (List.ofFn (fun i=>Sum.inl (j i)))
  have e(j:Fin 4→Fin p):make ![false,false,false,false] j=(fun i=>Sum.inl (j i)):=by funext i;fin_cases i <;>rfl
  have sym(j:Fin 4→Fin p)(σ:Equiv.Perm (Fin 4)):J (j∘σ)=J j:=
    population_word_perm P A kp Kp std sp (fun i j=>congrFun (congrFun fac i) j) (EmpiricalCube.cube_rectangle t)
      (σ.ofFn_comp_perm (fun i=>Sum.inl (j i)))
  have sy(i j:Fin p):correl P i j=correl P j i:=by simp [correl,mul_comm]
  simpa only [costPart,e,J,B] using wick_symmetric_price (correl P) sy J sym

private theorem move_div {α:Type*}[Fintype α](u v b:α→ℝ)(d:ℝ):
    (∑i,u i*b i)/d-(∑i,v i*b i)/d=∑i,(u i-v i)/d*b i:=by
  rw [sum_div,sum_div,←sum_sub_distrib];apply sum_congr rfl;intro _ _;ring

/-- The actual signed one-row retained term equals the entire quartic part of the
Section 2 operator. No distributional approximation or unspecified coefficient is used. -/
theorem native_signed_quartic {p}[NeZero p](P:RowLaw p){M L:ℝ}(mom:momentBound P 6 M)(mom4:momentBound P 4 L)
    (A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){t:ℝ}(tp:0<t)(G:Params p→ℝ)
    (sf:ContDiff ℝ 4 G)(eq:G=ᶠ[𝓝 0]gaussianBoundary A (EmpiricalCube.cube t))
    {κ K:ℝ}(kp:0<κ)(Kp:0<K)(std:standardRows P)(sp:spectralBounds P κ K)(fac:A*A.transpose=correl P):
    (∫x:Vec p,quarticOp (rowU x) (rowV (fun i=>x i^2)) G 0 ∂(P:Measure _))-
      (∫g:Vec p,quarticOp (rowU (A.mulVec g)) (rowV (fun _=>1)) G 0 ∂Occupancy.gaussianColumn p)=
    boxAction 6 (fun w=>(if grade degree w=4 then cw P w*B p A t w else 0)):=by
  rw [actual_observed_quartic P mom A H iv dh tp G sf eq,expected_ref_quartic A H iv dh tp G sf eq,fac,wick_cube_price P A kp Kp std sp fac,grade_four_action]
  let v:=fun (w:List (Slot p))=>fourthWordModel (correl P) (fourth P) w*B p A t w
  have conv{r}(s:Fin r→Bool)(h:patternGrade s=4):
      taggedSum (fun w=>cw P w*B p A t w) s=taggedSum v s:=by
    unfold taggedSum;apply sum_congr rfl;intro j _
    have a:=quartic_word P std mom4 (List.ofFn (make s j))
    simp only [makeDegree,h,if_pos] at a;exact congrArg (·*B p A t _) a
  rw [conv _ (by decide),conv _ (by decide),conv _ (by decide),conv _ (by decide),conv _ (by decide)]
  let D{r}(s:Fin r→Bool)(j:Fin r→Fin p):=B p A t (List.ofFn (make s j))
  have one{r}(s:Fin r→Bool)(u q:(Fin r→Fin p)→ℝ)(c:ℝ):
      costPart A t s u/c-costPart A t s q/c=∑j,(u j-q j)/c*D s j:=move_div u q _ c
  have obs{r}(s:Fin r→Bool):modelPart P A t s=costPart A t s (fun j=>∫x:Vec p,MomentJets.raw (weightedLabels s j) x ∂(P:Measure _)):=rfl
  have num:
      modelPart P A t ![false,false,false,false]/24-3*costPart A t ![false,false,false,false] (fun j=>correl P (j 0) (j 1)*correl P (j 2) (j 3))/24=
      taggedSum v ![false,false,false,false]:=by
    rw [obs];unfold costPart taggedSum
    rw [Finset.mul_sum,Finset.sum_div,Finset.sum_div,←Finset.sum_sub_distrib];apply sum_congr rfl;intro j _
    simp [v,fourthWordModel,List.ofFn_succ,weightedLabels,MomentJets.raw,make,B,fourth,mul_assoc]
    ring
  have mix1:
      modelPart P A t ![false,false,true]/6-costPart A t ![false,false,true] (fun j=>correl P (j 0) (j 1))/6=
      taggedSum v ![false,false,true]:=by
    rw [obs,one];unfold taggedSum;apply sum_congr rfl;intro j _
    simp [v,D,weightedLabels,List.ofFn_succ,make,fourthWordModel,MomentJets.raw,fourth,mul_assoc]
  have mix2:
      modelPart P A t ![false,true,false]/6-costPart A t ![false,true,false] (fun j=>correl P (j 0) (j 2))/6=
      taggedSum v ![false,true,false]:=by
    rw [obs,one];unfold taggedSum;apply sum_congr rfl;intro j _
    simp [v,D,weightedLabels,List.ofFn_succ,make,fourthWordModel,MomentJets.raw,fourth,mul_assoc,mul_comm,mul_left_comm]
  have mix3:
      modelPart P A t ![true,false,false]/6-costPart A t ![true,false,false] (fun j=>correl P (j 1) (j 2))/6=
      taggedSum v ![true,false,false]:=by
    rw [obs,one];unfold taggedSum;apply sum_congr rfl;intro j _
    simp [v,D,weightedLabels,List.ofFn_succ,make,fourthWordModel,MomentJets.raw,fourth,mul_assoc,mul_comm,mul_left_comm]
  have mix4:
      modelPart P A t ![true,true]/2-costPart A t ![true,true] (fun _=>1)/2=taggedSum v ![true,true]:=by
    rw [obs,one];unfold taggedSum;apply sum_congr rfl;intro j _
    simp [v,D,weightedLabels,List.ofFn_succ,make,fourthWordModel,MomentJets.raw,fourth,mul_assoc]
  linarith only [num,mix1,mix2,mix3,mix4]

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.native_signed_quartic
