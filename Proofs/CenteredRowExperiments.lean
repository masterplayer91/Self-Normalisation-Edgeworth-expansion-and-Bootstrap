import ActualOrthantGaussian
open MeasureTheory Set Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification
variable {Ω:Type*}[MeasurableSpace Ω] {p:ℕ}
def centeredLaw (μ:Measure Ω)[IsProbabilityMeasure μ](Y:Ω→Vec p)(m:Measurable Y)(b:Vec p):RowLaw p:=
  ⟨μ.map (fun x=>Y x-b),isProbabilityMeasure_map (m.sub_const b).aemeasurable⟩

theorem centeredLaw_integral (μ:Measure Ω)[IsProbabilityMeasure μ](Y:Ω→Vec p)(m:Measurable Y)(b:Vec p)
    (g:Vec p→ℝ)(me:Measurable g):
    (∫z,g z ∂(centeredLaw μ Y m b:Measure (Vec p)))=∫x,g (Y x-b) ∂μ:=
  integral_map (m.sub_const b).aemeasurable me.aestronglyMeasurable

theorem centeredLaw_inputs (μ:Measure Ω)[IsProbabilityMeasure μ](Y:Ω→Vec p)(m:Measurable Y)(b:Vec p){J:ℝ}
    (mean:∀i,(∫x,Y x i-b i ∂μ)=0)
    (third:∀i,Integrable (fun x=>|Y x i-b i|^3) μ ∧ (∫x,|Y x i-b i|^3 ∂μ)≤J):
    let Q:=centeredLaw μ Y m b
    (∀i,(∫z:Vec p,z i ∂(Q:Measure (Vec p)))=0) ∧ momentBound Q 3 J ∧
      ∀i j,correl Q i j=∫x,(Y x i-b i)*(Y x j-b j) ∂μ:=by
  intro Q
  refine ⟨fun i=>(centeredLaw_integral μ Y m b _ (measurable_pi_apply i)).trans (mean i),?_,?_⟩
  · intro i
    have eq(z:Vec p):|z i|^(3:ℝ)=|z i|^3:=Real.rpow_natCast _ 3
    simp_rw [eq]
    have me:Measurable (fun z:Vec p=>|z i|^3):=(measurable_pi_apply i).abs.pow_const (3:ℕ)
    exact ⟨(integrable_map_measure me.aestronglyMeasurable (m.sub_const b).aemeasurable).2 (third i).1,
      (centeredLaw_integral μ Y m b _ me).trans_le (third i).2⟩
  · intro i j;exact centeredLaw_integral μ Y m b _ ((measurable_pi_apply i).mul (measurable_pi_apply j))

/-- Equality of the original-array event and the centered pushforward iid
experiment, including the exact displacement n h b in every coordinate. -/
theorem centered_sum_event (μ:Measure Ω)[IsProbabilityMeasure μ](Y:Ω→Vec p)(m:Measurable Y)(b:Vec p)
    (n:ℕ)(h:ℝ)(t:Vec p):
    let Q:=centeredLaw μ Y m b
    (Measure.pi (fun _:Fin n=>μ)).real {z|∀j,h*(∑i,Y (z i) j)≤t j}=
      cdf (sums ((Q:Measure (Vec p)).map (fun z=>h • z)) n) (fun j=>t j-n*h*b j):=by
  intro Q
  let g:=fun z:Ω=>h • (Y z-b)
  let D:Measure (Vec p):=(Q:Measure (Vec p)).map (fun z=>h • z)
  have mg:Measurable g:=(m.sub_const b).const_smul h
  have mp:MeasurePreserving g μ D:=by
    refine ⟨mg,?_⟩
    change μ.map g=(μ.map (fun x=>Y x-b)).map (fun z=>h • z)
    exact (Measure.map_map (show Measurable (fun z:Vec p=>h • z) from measurable_id.const_smul h) (m.sub_const b)).symm
  have pr:=measurePreserving_pi (fun _:Fin n=>μ) (fun _=>D) (fun _=>mp)
  have sm:Measurable (fun z:Fin n→Vec p=>∑i,z i):=by fun_prop
  let A:=lowerBox (fun j=>t j-(n:ℝ)*h*b j)
  have ma:MeasurableSet A:=lowerBox_meas _
  change _=(sums D n).real A
  rw [sums,map_measureReal_apply sm ma,←pr.measureReal_preimage ((sm ma).nullMeasurableSet)]
  congr 1;ext z
  change (∀j,h*(∑i,Y (z i) j)≤t j)↔∀j,(∑i,g (z i)) j≤t j-(n:ℝ)*h*b j
  apply forall_congr';intro j
  have id:(∑i,g (z i)) j=h*(∑i,Y (z i) j)-(n:ℝ)*h*b j:=by
    simp only [sum_apply,g,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  rw [id];exact (sub_le_sub_iff_right _).symm
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.centered_sum_event
