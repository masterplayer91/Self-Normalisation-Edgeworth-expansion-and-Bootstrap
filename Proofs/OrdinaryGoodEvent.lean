import OrdinaryFaceAlgebra
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalMoments

def foldBudget (p:ℕ)(M h:ℝ):ℝ:=
  let J:=(p:ℝ)*M
  (p:ℝ)^2*(2*h*J+2*(h*J)^2)+(p:ℝ)*(2*h^2+2*(h^2*J)^2)+h*(1+J)

def badFit {m k p:ℕ}(P:RowLaw p)(h r:ℝ):Set (Rows m p×Rows k p):=
  {z|(∃i,mask h (glue m k z i)≠glue m k z i) ∨ r≤foldWidth P h z.1+foldWidth P h z.2}

theorem deletion_cost {n p:ℕ}[NeZero p](P:RowLaw p){M h:ℝ}(mom:momentBound P 3 M)
    (hp:0<h)(hs:(n:ℝ)*h^2=1):
    (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {x:Rows n p|∃i, mask h (x i)≠x i}≤h*((p:ℝ)*M):=by
  let μ:=(P:Measure (Vec p))
  letI:IsProbabilityMeasure μ:=P.2
  let Q:=Measure.pi (fun _:Fin n=>μ)
  let S:={x:Vec p|1≤h^3*‖x‖^3}
  have ms:MeasurableSet S:=measurableSet_le measurable_const (measurable_const.mul (measurable_id.norm.pow_const _))
  obtain ⟨i0,q0⟩:=sup_third P mom
  have mass:μ.real S≤h^3*((p:ℝ)*M):=by
    have b:=mul_meas_ge_le_integral_of_nonneg (f:=fun x:Vec p=>h^3*‖x‖^3) (μ:=μ)
      (ae_of_all _ (fun x=>by change 0≤h^3*‖x‖^3;positivity)) (i0.const_mul _) 1
    rw [one_mul,integral_const_mul] at b
    exact b.trans (mul_le_mul_of_nonneg_left q0 (by positivity))
  have inc:{x:Rows n p|∃i,mask h (x i)≠x i}⊆⋃i:Fin n,(fun x:Rows n p=>x i) ⁻¹' S:=by
    rintro x ⟨i,hn⟩;apply mem_iUnion.mpr;refine ⟨i,?_⟩
    have w:1≤h*‖x i‖:=le_of_not_ge (fun z=>hn (by simp [mask,z]))
    change 1≤h^3*‖x i‖^3;simpa only [mul_pow] using one_le_pow₀ (n:=3) w
  have each(i:Fin n):Q.real ((fun x:Rows n p=>x i) ⁻¹' S)=μ.real S:=
    congrArg ENNReal.toReal ((projection_preserves μ i).measure_preimage ms.nullMeasurableSet)
  apply (measureReal_mono inc).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  change (∑i:Fin n,Q.real ((fun x:Rows n p=>x i) ⁻¹' S))≤_
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _)).trans_eq (by calc
    (n:ℝ)*(h^3*((p:ℝ)*M))=((n:ℝ)*h^2)*(h*((p:ℝ)*M)):=by ring
    _=_:=by rw [hs,one_mul])

theorem badFit_cost {p m k:ℕ}[NeZero p](P:RowLaw p){M h r:ℝ}(std:standardRows P)(mom:momentBound P 3 M)
    (hp:0<h)(rp:0<r)(mp:0<m)(kp:0<k)(hs:((m+k:ℕ):ℝ)*h^2=1):
    let μ:=(P:Measure (Vec p)); let Q:=(Measure.pi (fun _:Fin m=>μ)).prod (Measure.pi (fun _:Fin k=>μ))
    Q.real (badFit (m:=m) (k:=k) P h r)≤h*((p:ℝ)*M)+2*foldBudget p M h/r:=by
  intro μ Q
  letI:IsProbabilityMeasure μ:=P.2
  let M₁:=Measure.pi (fun _:Fin m=>μ);let M₂:=Measure.pi (fun _:Fin k=>μ)
  letI:IsProbabilityMeasure M₁:=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure M₂:=Measure.pi.instIsProbabilityMeasure _
  let E:={x:Rows (m+k) p|∃i,mask h (x i)≠x i}
  let A:=(glue m k) ⁻¹' E
  let W:=fun z:Rows m p×Rows k p=>foldWidth P h z.1+foldWidth P h z.2
  have del:Q.real A≤h*((p:ℝ)*M):=by
    have eq':Q.real A=(Measure.pi (fun _:Fin (m+k)=>μ)).real E:=by
      rw [←(glue_preserves μ m k).map_eq];simp only [Measure.real,(glue m k).measurableEmbedding.map_apply];rfl
    exact eq'.trans_le (deletion_cost P mom hp hs)
  obtain ⟨_,pp₁,i₁,b₁⟩:=foldWidth_budget P std mom hp mp (Nat.le_add_right m k) hs
  obtain ⟨_,pp₂,i₂,b₂⟩:=foldWidth_budget P std mom hp kp (Nat.le_add_left k m) hs
  let U:=fun z:Rows m p×Rows k p=>foldWidth P h z.1
  let V:=fun z:Rows m p×Rows k p=>foldWidth P h z.2
  have q₁:MeasurePreserving Prod.fst Q M₁:=⟨measurable_fst,by dsimp only [Q,M₁];simp⟩
  have q₂:MeasurePreserving Prod.snd Q M₂:=⟨measurable_snd,by dsimp only [Q,M₂];simp⟩
  have iu:Integrable U Q:=(q₁.integrable_comp i₁.aestronglyMeasurable).mpr i₁
  have iv:Integrable V Q:=(q₂.integrable_comp i₂.aestronglyMeasurable).mpr i₂
  have iw:Integrable W Q:=iu.add iv
  have mark:=mul_meas_ge_le_integral_of_nonneg (μ:=Q) (f:=W)
    (ae_of_all _ (fun z=>add_nonneg (pp₁ z.1) (pp₂ z.2))) iw r
  have ew:(∫z,W z ∂Q)≤2*foldBudget p M h:=by
    change (∫z,U z+V z ∂Q)≤_;rw [integral_add iu iv,integral_fun_fst,integral_fun_snd]
    simp only [measureReal_univ_eq_one,one_smul]
    change (∫x,foldWidth P h x ∂M₁)≤foldBudget p M h at b₁
    change (∫x,foldWidth P h x ∂M₂)≤foldBudget p M h at b₂
    linarith
  have bound:Q.real {z|r≤W z}≤2*foldBudget p M h/r:=(le_div_iff₀ rp).2 (by simpa only [mul_comm r] using mark.trans ew)
  change Q.real (A∪{z|r≤W z})≤_
  exact (measureReal_union_le ..).trans (add_le_add del bound)

end SelfNormalized.OrdinaryCLT
