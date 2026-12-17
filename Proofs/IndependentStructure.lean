import ProjectionGaussian
import TranslationCorrection
import TwoTermProducts
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators Matrix ENNReal
open ShiftedInversion (freq)

theorem splitIntegral {p} (μ:Fin p→Measure ℝ) [∀j,IsProbabilityMeasure (μ j)](f:Fin p→ℝ→ℝ):
    (∫x:Vec p,∏j,f j (x j) ∂Measure.pi μ)=∏j,∫t,f j t ∂μ j:=by
  let Z (j:Fin p):MeasureSpace ℝ:=⟨μ j⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin p) _ (fun _=>ℝ) f Z
    (fun j=>inferInstanceAs (SigmaFinite (μ j)))

theorem evalIntegral {p} (μ:Fin p→Measure ℝ) [∀j,IsProbabilityMeasure (μ j)]
    (i:Fin p) (f:ℝ→ℝ): (∫x:Vec p,f (x i) ∂Measure.pi μ)=∫t,f t ∂μ i:=by
  classical
  let F:=fun j:Fin p=>fun t:ℝ=>if i=j then f t else 1
  have s:=splitIntegral μ F
  have pf (x:Vec p):(∏j,F j (x j))=f (x i):=by simp [F]
  have pi (j:Fin p):(∫t,F j t ∂μ j)=if i=j then ∫t,f t ∂μ j else 1:=by
    by_cases e:i=j <;> simp [F,e]
  simpa only [pf,pi,Finset.prod_ite_eq,Finset.mem_univ,if_true] using s

theorem diagonalMoments {p} (P:RowLaw p)(μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ)(std:standardRows P):
    (∀i j,correl P i j=if i=j then 1 else 0) ∧
    (∀i j k,third P i j k=if i=j ∧ i=k then ∫t:ℝ,t^3 ∂μ i else 0):=by
  classical
  have mean (i:Fin p):(∫t:ℝ,t ∂μ i)=0:=by
    have s:=(std i).1
    rw [pop] at s
    exact (evalIntegral μ i id).symm.trans s
  constructor
  · intro i j
    by_cases e:i=j
    · subst j;simpa using (std i).2
    simp only [if_neg e,correl,pop]
    let F:=fun (a:Fin p) (t:ℝ)=>(if i=a then t else 1)*(if j=a then t else 1)
    have pf (x:Vec p):(∏a,F a (x a))=x i*x j:=by simp only [F,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_univ,if_true]
    have s:=splitIntegral μ F
    simp_rw [pf] at s
    rw [s]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [F,Ne.symm e] using mean i)
  · intro i j k
    by_cases d:i=j ∧ i=k
    · obtain ⟨rfl,rfl⟩:=d
      simp only [true_and,if_true,third,pop]
      simpa only [pow_succ,pow_zero,one_mul] using evalIntegral μ i (fun t=>t*t*t)
    simp only [if_neg d,third,pop]
    let F:=fun (a:Fin p) (t:ℝ)=>(if i=a then t else 1)*(if j=a then t else 1)*(if k=a then t else 1)
    have pf (x:Vec p):(∏a,F a (x a))=x i*x j*x k:=by simp only [F,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_univ,if_true]
    have s:=splitIntegral μ F
    simp_rw [pf] at s
    rw [s]
    by_cases e:i=j
    · subst j
      have ek:i≠k:=fun h=>d ⟨rfl,h⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simpa [F,ek] using mean k)
    by_cases e':i=k
    · subst k
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [F,e] using mean j)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [F,Ne.symm e,Ne.symm e'] using mean i)

theorem shiftProduct {p}(A:Matrix (Fin p) (Fin p) ℝ)(gram:A*A.transpose=1)
    (I:Fin p→Set ℝ)(hI:∀j,MeasurableSet (I j))(u:Vec p):
    shiftProbability A (Set.univ.pi I) u=∏j,gMass (I j) (u j):=by
  let J:=fun j=>back (u j) (I j)
  have mj:MeasurableSet (Set.univ.pi J):=MeasurableSet.univ_pi (fun j=>(measurable_id'.add_const _) (hI j))
  have e:=matchedGaussian A 1 (by simpa using gram) (Set.univ.pi J) mj
  change (freq p).real (A.mulVec ⁻¹' (Set.univ.pi J))=_
  rw [e]
  have iden:(1:Matrix (Fin p) (Fin p) ℝ).mulVec=id:=funext (fun _=>Matrix.one_mulVec _)
  simp only [iden,Set.preimage_id,Measure.real,freq,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  simpa [gMass,J] using gaussian_shift (hI j) (u j) 0

def otherMass {p}(I:Fin p→Set ℝ)(j:Fin p)(u:Vec p):ℝ:=
   ∏i∈Finset.univ.erase j,gMass (I i) (u i)

theorem repeatedDerivative {p}(I:Fin p→Set ℝ)(hI:∀j,MeasurableSet (I j))(j:Fin p)(r:ℕ)(u:Vec p):
    shiftUpdates (fun v=>∏i,gMass (I i) (v i)) (List.replicate r j) u=
      gd (I j) r (u j)*otherMass I j u:=by
  induction r generalizing u with
  | zero=>simpa [gd,otherMass,shiftUpdates] using
      (Finset.mul_prod_erase Finset.univ (fun i=>gMass (I i) (u i)) (Finset.mem_univ j)).symm
  | succ r ih=>
    rw [List.replicate_succ,shiftUpdates]
    simp_rw [ih,Function.update_self]
    have freeze (t:ℝ):otherMass I j (Function.update u j (u j+t))=otherMass I j u:=by
      apply Finset.prod_congr rfl;intro i hi
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp_rw [freeze]
    have h:HasDerivAt (fun t:ℝ=>u j+t) 1 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_add (u j)
    simpa using (((gd_deriv (hI j) r (u j+0)).comp 0 h).mul_const (otherMass I j u)).deriv

theorem repeatD {p}(A:Matrix (Fin p) (Fin p) ℝ)(gram:A*A.transpose=1)
    (I:Fin p→Set ℝ)(hI:∀j,MeasurableSet (I j))(j:Fin p)(r:ℕ):
    translationD A (Set.univ.pi I) (List.replicate r j)=gd (I j) r 0*otherMass I j 0:=by
  rw [translationD_is_shift,funext (shiftProduct A gram I hI),repeatedDerivative I hI];rfl

theorem productFirstCorrection {p}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ)(std:standardRows P)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j)
    (I:Fin p→Set ℝ)(hI:∀j,MeasurableSet (I j)):
    firstCorrection P A (Set.univ.pi I)=∑j, (∫t:ℝ,t^3 ∂μ j)*
      (-gd (I j) 3 0/3-gd (I j) 1 0/2)*otherMass I j 0:=by
  classical
  obtain ⟨cv,sk⟩:=diagonalMoments P μ pop std
  have gram:A*A.transpose=1:=by ext i j;simpa [Matrix.mul_apply,Matrix.one_apply,Matrix.transpose_apply,cv] using fac i j
  have D1 (j):translationD A (Set.univ.pi I) [j]=gd (I j) 1 0*otherMass I j 0:=repeatD A gram I hI j 1
  have D3 (j):translationD A (Set.univ.pi I) [j,j,j]=gd (I j) 3 0*otherMass I j 0:=repeatD A gram I hI j 3
  have sum3 (i:Fin p):(∑j,∑l,third P i j l*translationD A (Set.univ.pi I) [i,j,l])=(∫t:ℝ,t^3 ∂μ i)*translationD A (Set.univ.pi I) [i,i,i]:=by
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i] <;> simp_all [sk,Ne.symm]
  unfold firstCorrection
  simp_rw [sum3]
  simp only [sk,cv,ite_and,ite_mul,zero_mul,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,true_and]
  simp only [D3,D1,←Finset.sum_div,←Finset.sum_sub_distrib]
  simp only [Finset.sum_div,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro j _;ring

end SelfNormalized.IndependentExpansion
