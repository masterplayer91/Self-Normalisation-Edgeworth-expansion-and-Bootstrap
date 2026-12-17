import FittedCubeInclusion
import FaceFloor
open MeasureTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem sliced (P:Measure X)(Q:Measure Y)[IsProbabilityMeasure P][IsProbabilityMeasure Q]
    (S:Set (X×Y))(ms:MeasurableSet S):
    Integrable (fun x=>Q.real ((Prod.mk x) ⁻¹' S)) P ∧
    (P.prod Q).real S=∫x,Q.real ((Prod.mk x) ⁻¹' S) ∂P:=by
  constructor
  · apply (integrable_const (μ:=P) (1:ℝ)).mono'
      (measurable_measure_prodMk_left ms).ennreal_toReal.aestronglyMeasurable
    exact ae_of_all _ fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg] using (measureReal_le_one (μ:=Q) (s:=(Prod.mk x) ⁻¹' S))
  · simp only [measureReal_def,Measure.prod_apply ms]
    exact (integral_toReal (measurable_measure_prodMk_left ms).aemeasurable (ae_of_all _ (fun _=>measure_lt_top Q _))).symm

private theorem slice_bound (P:Measure X)(Q:Measure Y)[IsProbabilityMeasure P][IsProbabilityMeasure Q]
    (f:X→ℝ)(g:Y→ℝ)(u:X→ℝ)(a C e:ℝ)(mf:Measurable f)(mg:Measurable g)
    (mu:Measurable u)(iu:Integrable u P)(up:∀x,0≤u x)
    (strip:∀a w:ℝ,0≤w→Q.real {y| |g y-a|≤w}≤C*w+e):
    (P.prod Q).real {z:X×Y| |g z.2-(a-f z.1)|≤u z.1}≤ C*(∫x,u x ∂P)+e:=by
  let S:={z:X×Y| |g z.2-(a-f z.1)|≤u z.1}
  have ms:MeasurableSet S:=by unfold S;apply measurableSet_le <;>fun_prop
  obtain ⟨ii,eq⟩:=sliced P Q S ms
  change (P.prod Q).real S≤_
  rw [eq]
  apply (integral_mono ii ((iu.const_mul C).add (integrable_const _)) (fun x=>strip (a-f x) (u x) (up x))).trans_eq
  change (∫x,C*u x+e ∂P)=_
  rw [integral_add (iu.const_mul C) (integrable_const _),integral_const_mul];simp

/-- Independent blocks may have different sizes and laws. Even sample size
is unnecessary. Each random width is paid using the opposite block. -/
theorem unequal_face_charge (P:Measure X)(Q:Measure Y)[IsProbabilityMeasure P][IsProbabilityMeasure Q]
    (E:Set (X×Y))(f:X→ℝ)(g:Y→ℝ)(u:X→ℝ)(v:Y→ℝ)(a C e:ℝ)
    (mf:Measurable f)(mg:Measurable g)(mu:Measurable u)(mv:Measurable v)
    (iu:Integrable u P)(iv:Integrable v Q)(up:∀x,0≤u x)(vp:∀y,0≤v y)
    (incl:∀x y,(x,y)∈E→|f x+g y-a|≤u x+v y)
    (sx:∀a w:ℝ,0≤w→P.real {x| |f x-a|≤w}≤C*w+e)
    (sy:∀a w:ℝ,0≤w→Q.real {y| |g y-a|≤w}≤C*w+e):
    (P.prod Q).real E≤2*C*((∫x,u x ∂P)+(∫y,v y ∂Q))+2*e:=by
  let A:={z:X×Y| |g z.2-(a-f z.1)|≤2*u z.1}
  let B:={z:Y×X| |f z.2-(a-g z.1)|≤2*v z.1}
  have mb:MeasurableSet B:=by unfold B;apply measurableSet_le <;>fun_prop
  have inc:E⊆A∪Prod.swap ⁻¹' B:=by
    rintro ⟨x,y⟩ h
    have i:=incl x y h
    rcases le_total (v y) (u x) with h|h
    · left;change |g y-(a-f x)|≤2*u x
      rw [show g y-(a-f x)=f x+g y-a by ring];linarith only [i,h]
    · right;change |f x-(a-g y)|≤2*v y
      rw [show f x-(a-g y)=f x+g y-a by ring];linarith only [i,h]
  have ax:=slice_bound P Q f g (fun x=>2*u x) a C e mf mg (mu.const_mul 2) (iu.const_mul 2) (fun x=>mul_nonneg (by norm_num) (up x)) sy
  have by':=slice_bound Q P g f (fun y=>2*v y) a C e mg mf (mv.const_mul 2) (iv.const_mul 2) (fun y=>mul_nonneg (by norm_num) (vp y)) sx
  have swap:(P.prod Q).real (Prod.swap ⁻¹' B)=(Q.prod P).real B:=by
    simp only [measureReal_def];rw [←Measure.map_apply measurable_swap mb,Measure.prod_swap]
  change (P.prod Q).real A≤_ at ax
  change (Q.prod P).real B≤_ at by'
  simp only [integral_const_mul] at ax by'
  apply (measureReal_mono inc).trans ((measureReal_union_le ..).trans ?_)
  rw [swap];linarith only [ax,by']

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.unequal_face_charge
