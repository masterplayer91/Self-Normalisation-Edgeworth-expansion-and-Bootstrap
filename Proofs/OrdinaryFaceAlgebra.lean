import OrdinaryFoldBudgets
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary

theorem sum_glue {X:Type*}[MeasurableSpace X]{m k:ℕ}(z:(Fin m→X)×(Fin k→X))(f:X→ℝ):
    (∑i,f (glue m k z i))=(∑i,f (z.1 i))+(∑i,f (z.2 i)):=by
  let e:Fin m ⊕ Fin k ≃ Fin (m+k):=finSumFinEquiv
  rw [←Equiv.sum_comp e (fun i=>f (glue m k z i)),Fintype.sum_sum_type]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp only [glue,MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply,e,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm,Equiv.sumPiEquivProdPi_symm_apply]

theorem faceSum {p m:ℕ}(P:RowLaw p)(L:Fin p→Fin p→Fin p→ℝ)(h:ℝ)(x:Rows m p)(j:Fin p):
    (h*∑i,faceRow P L h (x i) j) =
    h*(∑i,mask h (x i) j) - ∑i,∑k,L j i k*scatterMark P h i k x:=by
  dsimp only [faceRow,faceCorrection,scatterMark,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,mul_sub]
  congr 1
  calc h*(h*∑r,∑i,∑k,L j i k*(mask h (x r) i*mask h (x r) k-correl P i k)) =
       ∑r,∑i,∑k,h*(h*(L j i k*(mask h (x r) i*mask h (x r) k-correl P i k))):=by simp_rw [Finset.mul_sum]
     _ = ∑i,∑k,∑r,h*(h*(L j i k*(mask h (x r) i*mask h (x r) k-correl P i k))):=by
       rw [Finset.sum_comm];congr 1;funext i;rw [Finset.sum_comm]
     _ = _:=by
       apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro k _;rw [Finset.mul_sum,Finset.mul_sum]
       apply Finset.sum_congr rfl;intro r _;ring

/-- All contributions to a fitted face, including the fitted critical value,
are charged to the two actual fold widths. -/
theorem fitted_face_linear {p m k:ℕ}(P:RowLaw p)(L:Fin p→Fin p→Fin p→ℝ){h H q d:ℝ}
    (hp:0<h)(Hp:0≤H)(t:Fin p→ℝ)(z:Rows m p×Rows k p)(j:Fin p)
    (untrim:∀i,mask h (glue m k z i)=glue m k z i)
    (taylor:
      |h*columnNorm (glue m k z) j*q-t j-
        (∑i,∑k', L j i k'*(scatterMark P h i k' z.1+scatterMark P h i k' z.2))| ≤
       H*((∑i,∑k', (scatterMark P h i k' z.1+scatterMark P h i k' z.2)^2)+
          (∑i,(meanMark h i z.1+meanMark h i z.2)^2)))
    (width:h*columnNorm (glue m k z) j*d≤H*h*(1+foldThird h z.1+foldThird h z.2)):
    |h*(∑i,glue m k z i j)-h*columnNorm (glue m k z) j*q-
      (h*(∑i,faceRow P L h (z.1 i) j)+h*(∑i,faceRow P L h (z.2 i) j)-t j)|+
      h*columnNorm (glue m k z) j*d≤
      (2*H)*foldWidth P h z.1+(2*H)*foldWidth P h z.2:=by
  have sum:(∑i,glue m k z i j)=(∑i,mask h (z.1 i) j)+(∑i,mask h (z.2 i) j):=by
    rw [←sum_glue z (fun y=>mask h y j)];simp_rw [untrim]
  have subEq:(∑i,∑k',L j i k'*(scatterMark P h i k' z.1+scatterMark P h i k' z.2))=
      (∑i,∑k',L j i k'*scatterMark P h i k' z.1)+(∑i,∑k',L j i k'*scatterMark P h i k' z.2):=by
    simp only [mul_add,Finset.sum_add_distrib]
  let E(r:ℕ)(x:Rows r p):=(∑i,∑k',scatterMark P h i k' x^2)+(∑i,meanMark h i x^2)
  have quad:((∑i,∑k', (scatterMark P h i k' z.1+scatterMark P h i k' z.2)^2)+
          (∑i,(meanMark h i z.1+meanMark h i z.2)^2))≤2*(E m z.1+E k z.2):=by
    have square(a b:ℝ):(a+b)^2≤2*(a^2+b^2):=by nlinarith only [sq_nonneg (a-b)]
    have e1:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin p) _=>Finset.sum_le_sum (s:=Finset.univ)
       (fun (j:Fin p) _=>square (scatterMark P h i j z.1) (scatterMark P h i j z.2)))
    have e2:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin p) _=>square (meanMark h i z.1) (meanMark h i z.2))
    dsimp only [E];simp only [←Finset.mul_sum,Finset.sum_add_distrib] at e1 e2;linarith only [e1,e2]
  rw [faceSum,faceSum,sum]
  have idt:(h*((∑i,mask h (z.1 i) j)+(∑i,mask h (z.2 i) j))-h*columnNorm (glue m k z) j*q-
       (h*(∑i,mask h (z.1 i) j)-(∑i,∑k',L j i k'*scatterMark P h i k' z.1)+
        (h*(∑i,mask h (z.2 i) j)-(∑i,∑k',L j i k'*scatterMark P h i k' z.2))-t j))=
       -(h*columnNorm (glue m k z) j*q-t j-
        (∑i,∑k', L j i k'*(scatterMark P h i k' z.1+scatterMark P h i k' z.2))):=by rw [subEq];ring
  rw [idt,abs_neg]
  have t1:0≤foldThird h z.1:=by dsimp [foldThird];positivity
  have t2:0≤foldThird h z.2:=by dsimp [foldThird];positivity
  change _≤(2*H)*(E m z.1+h*(1+foldThird h z.1))+(2*H)*(E k z.2+h*(1+foldThird h z.2))
  nlinarith only [taylor,mul_le_mul_of_nonneg_left quad Hp,width,mul_nonneg Hp hp.le,
    mul_nonneg (mul_nonneg Hp hp.le) t1,mul_nonneg (mul_nonneg Hp hp.le) t2]
end SelfNormalized.OrdinaryCLT
