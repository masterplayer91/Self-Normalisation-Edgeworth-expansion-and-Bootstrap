import OrdinaryFittedQuantiles

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT

private theorem slice {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S:Set (X×Y)) (hS:MeasurableSet S) :
    Integrable (fun x=>ν.real ((Prod.mk x) ⁻¹' S)) μ ∧
    (μ.prod ν).real S=∫x,ν.real ((Prod.mk x) ⁻¹' S) ∂μ:=by
  constructor
  · apply (integrable_const (μ:=μ) (1:ℝ)).mono'
      (measurable_measure_prodMk_left hS).ennreal_toReal.aestronglyMeasurable
    exact ae_of_all _ fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg] using
      (measureReal_le_one (μ:=ν) (s:=(Prod.mk x) ⁻¹' S))
  · simp only [measureReal_def,Measure.prod_apply hS]
    exact (integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (ae_of_all _ (fun _=>measure_lt_top ν _))).symm

private theorem single_slice {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f:X→ℝ) (g:Y→ℝ) (w:X→ℝ) (a C e:ℝ) (mf:Measurable f) (mg:Measurable g)
    (mw:Measurable w) (iw:Integrable w μ) (pw:∀x,0≤w x)
    (bound:∀t u:ℝ,0≤u→ν.real {y| |g y-t|≤u}≤C*u+e) :
    (μ.prod ν).real {z:X×Y| |f z.1+g z.2-a|≤2*w z.1} ≤
      2*C*(∫x,w x ∂μ)+e:=by
  let S:={z:X×Y| |f z.1+g z.2-a|≤2*w z.1}
  have ms:MeasurableSet S:=by dsimp [S];apply measurableSet_le <;> fun_prop
  obtain ⟨si,se⟩:=slice μ ν S ms
  have b(x:X): ν.real ((Prod.mk x) ⁻¹' S)≤(2*C)*w x+e:=by
    have idt:((Prod.mk x) ⁻¹' S)={y| |g y-(a-f x)|≤2*w x}:=by
      ext y;change |f x+g y-a|≤_ ↔ _;rw [show f x+g y-a=g y-(a-f x) by ring];rfl
    rw [idt];have v:=bound (a-f x) (2*w x) (by linarith only [pw x]);linarith
  change (μ.prod ν).real S≤_
  rw [se];apply (integral_mono si ((iw.const_mul _).add (integrable_const _)) b).trans_eq
  change (∫x,(2*C)*w x+e ∂μ)=_
  rw [integral_add (iw.const_mul _) (integrable_const _),integral_const_mul,integral_const];simp

/-- Unequal or differently distributed independent folds. Their random widths
may depend on all observations in their own fold. This pays for a disagreement
with any of the p faces, including ties in either law. -/
theorem fold_crossings {X Y J:Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype J]
    (μ:Measure X) (ν:Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f:J→X→ℝ) (g:J→Y→ℝ) (w:X→ℝ) (v:Y→ℝ) (a:J→ℝ) (C e:ℝ)
    (mf:∀j,Measurable (f j)) (mg:∀j,Measurable (g j))
    (mw:Measurable w) (mv:Measurable v) (iw:Integrable w μ) (iv:Integrable v ν)
    (pw:∀x,0≤w x) (pv:∀y,0≤v y)
    (sf:∀j t u,0≤u→μ.real {x| |f j x-t|≤u}≤C*u+e)
    (sg:∀j t u,0≤u→ν.real {y| |g j y-t|≤u}≤C*u+e) :
    (μ.prod ν).real {z:X×Y|∃j,|f j z.1+g j z.2-a j|≤w z.1+v z.2} ≤
      (Fintype.card J:ℝ)*(2*C*((∫x,w x ∂μ)+(∫y,v y ∂ν))+2*e):=by
  classical
  let S(j:J):={z:X×Y| |f j z.1+g j z.2-a j|≤2*w z.1}
  let T(j:J):={z:Y×X| |g j z.1+f j z.2-a j|≤2*v z.1}
  have b(j:J): (μ.prod ν).real (S j ∪ Prod.swap ⁻¹' (T j))≤
      2*C*((∫x,w x ∂μ)+(∫y,v y ∂ν))+2*e:=by
    have mt:MeasurableSet (T j):=by dsimp [T];apply measurableSet_le <;> fun_prop
    have swap:(μ.prod ν).real (Prod.swap ⁻¹' (T j))=(ν.prod μ).real (T j):=by
      simp only [measureReal_def];rw [←Measure.map_apply measurable_swap mt,Measure.prod_swap]
    apply (measureReal_union_le _ _).trans
    rw [swap]
    have e1:=single_slice μ ν (f j) (g j) w (a j) C e (mf j) (mg j) mw iw pw (sg j)
    have e2:=single_slice ν μ (g j) (f j) v (a j) C e (mg j) (mf j) mv iv pv (sf j)
    change (μ.prod ν).real (S j)≤_ at e1
    change (ν.prod μ).real (T j)≤_ at e2
    linarith
  have incl:{z:X×Y|∃j,|f j z.1+g j z.2-a j|≤w z.1+v z.2}⊆⋃ j,S j ∪ Prod.swap ⁻¹' T j:=by
    rintro ⟨x,y⟩ ⟨j,bj⟩
    apply mem_iUnion.mpr;refine ⟨j,?_⟩
    rcases le_total (v y) (w x) with vv|vv
    · left;change |f j x+g j y-a j|≤2*w x
      change |f j x+g j y-a j|≤w x+v y at bj;linarith
    · right;change |g j y+f j x-a j|≤2*v y
      rw [add_comm (g j y)];change |f j x+g j y-a j|≤w x+v y at bj;linarith
  apply (measureReal_mono incl).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>b j)

end SelfNormalized.OrdinaryCLT
