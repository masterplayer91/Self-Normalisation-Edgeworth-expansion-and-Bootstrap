import OrdinaryFoldCrossing
import EmpiricalSixthWidth
import PrepivotRate
open MeasureTheory Real Set
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot

/-- A chart for the distribution of the actual rank on a regular set. A jump
at either endpoint is permitted. Only the deterministic-width conditional
cdf is approximated here. -/
def RankChart {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(E:Set Ω)(f:Ω→ℝ)
    (L e c:ℝ):Prop:=∃G:ℝ→ℝ,
    (∀t∈Icc (-c) c, |μ.real (E∩{x|f x≤t})-G t|≤e) ∧
    ∀s∈Icc (-c) c,∀t∈Icc (-c) c, |G s-G t|≤L*|s-t|

theorem chart_closed_strip {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    {E:Set Ω}(mE:MeasurableSet E){f:Ω→ℝ}(mf:Measurable f){L e c:ℝ}
    (lp:0≤L)(ep:0≤e)(cp:0<c)(fit:RankChart μ E f L e c)
    {u:ℝ}(up:0≤u):
    μ.real (E∩{x| |f x|≤u}) ≤ (2*L+2/c)*u+2*e:=by
  obtain ⟨G,gd,gl⟩:=fit
  by_cases small:u<c/2
  · have ad : ∀d:ℝ,0<d→d≤c/2→μ.real (E∩{x| |f x|≤u})≤2*L*u+2*e+L*d:=by
      intro d dp ds
      let A:=E∩{x|f x≤u};let B:=E∩{x|f x≤ -u-d}
      have ma:MeasurableSet A:=mE.inter (measurableSet_le mf measurable_const)
      have mb:MeasurableSet B:=mE.inter (measurableSet_le mf measurable_const)
      have ba:B⊆A:=fun x hx=>⟨hx.1,le_trans hx.2 (show -u-d≤u by linarith)⟩
      have subs:E∩{x| |f x|≤u} ⊆ A\B:=by
        rintro x ⟨ex,hx⟩;change |f x|≤u at hx
        obtain ⟨lx,rx⟩:=abs_le.mp hx;refine ⟨⟨ex,rx⟩,?_⟩
        rintro ⟨_,hb⟩;change f x≤ -u-d at hb;linarith
      have z:μ.real (A\B)=μ.real A-μ.real B:=measureReal_diff ba mb
      have uc:u∈Icc (-c) c:=⟨by linarith,by linarith⟩
      have dc:-u-d∈Icc (-c) c:=⟨by linarith,by linarith⟩
      have q:μ.real (E∩{x| |f x|≤u})≤μ.real A-μ.real B:=(measureReal_mono subs).trans_eq z
      have aa:=abs_le.mp (gd u uc);have bb:=abs_le.mp (gd (-u-d) dc)
      have gg:= (abs_le.mp (gl u uc (-u-d) dc)).2
      rw [abs_of_nonneg (by linarith :0≤u-(-u-d))] at gg
      dsimp only [A,B] at q
      nlinarith only [q,aa.2,bb.1,gg]
    have close:μ.real (E∩{x| |f x|≤u})≤2*L*u+2*e:=by
      apply le_of_forall_pos_le_add
      intro ε εp
      let d:=min (c/2) (ε/(L+1))
      have pos:0<d:=lt_min (half_pos cp) (div_pos εp (by linarith))
      have s:=ad d pos (min_le_left ..)
      have h:d*(L+1)≤ε:=(le_div_iff₀ (by linarith:0<L+1)).mp (min_le_right ..)
      nlinarith only [s,h,pos]
    nlinarith only [close,mul_nonneg (show 0≤2/c by positivity) up]
  · have h:1≤(2/c)*u:=by
      rw [div_mul_eq_mul_div,le_div_iff₀ cp];linarith only [le_of_not_gt small]
    nlinarith only [measureReal_le_one (μ:=μ) (s:=E∩{x| |f x|≤u}),h,ep,mul_nonneg lp up]

private theorem partial_strip {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)(ν:Measure Y)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (E:Set (X×Y))(mE:MeasurableSet E)(F:X×Y→ℝ)(mf:Measurable F)
    (w:X→ℝ)(mw:Measurable w)(iw:Integrable w μ)(pw:∀x,0≤w x)
    {L e c:ℝ}(lp:0≤L)(ep:0≤e)(cp:0<c)
    (fit:∀ᵐx ∂μ,RankChart ν ((Prod.mk x) ⁻¹' E) (fun y=>F (x,y)) L e c):
    (μ.prod ν).real (E∩{z| |F z|≤2*w z.1})≤
      2*(2*L+2/c)*(∫x,w x ∂μ)+2*e:=by
  let S:=E∩{z| |F z|≤2*w z.1}
  have ms:MeasurableSet S:=mE.inter (measurableSet_le mf.abs (measurable_const.mul (mw.comp measurable_fst)))
  have msec:Measurable (fun x=>ν.real ((Prod.mk x) ⁻¹' S)):=(measurable_measure_prodMk_left ms).ennreal_toReal
  have si:Integrable (fun x=>ν.real ((Prod.mk x) ⁻¹' S)) μ:=by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' msec.aestronglyMeasurable
    exact ae_of_all _ fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] using
      (measureReal_le_one (μ:=ν) (s:=(Prod.mk x) ⁻¹' S))
  have eq:(μ.prod ν).real S=∫x,ν.real ((Prod.mk x) ⁻¹' S) ∂μ:=by
    simp only [measureReal_def,Measure.prod_apply ms]
    exact (integral_toReal (measurable_measure_prodMk_left ms).aemeasurable
      (ae_of_all _ (fun _=>measure_lt_top ν _))).symm
  change (μ.prod ν).real S≤_;rw [eq]
  have pt:∀ᵐx ∂μ,ν.real ((Prod.mk x) ⁻¹' S)≤2*(2*L+2/c)*w x+2*e:=by
    filter_upwards [fit] with x hx
    have mx:Measurable (Prod.mk x:Y→X×Y):=measurable_const.prodMk measurable_id
    have ss:=chart_closed_strip ν (mx mE) (mf.comp mx) lp ep cp hx (show 0≤2*w x by linarith [pw x])
    exact ss.trans_eq (by ring)
  apply (integral_mono_ae si ((iw.const_mul _).add (integrable_const _)) pt).trans_eq
  change (∫x,2*(2*L+2/c)*w x+2*e ∂μ)=_
  rw [integral_add (iw.const_mul _) (integrable_const _),integral_const_mul,integral_const];simp

/-- Anticoncentration at a genuinely same-sample fitted rank. Both the event
and its center can depend jointly on the two blocks. The smooth chart for a
frozen block may itself depend on all observations in that block. -/
theorem two_fold_rank_crossing {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)(ν:Measure Y)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (E:Set (X×Y))(mE:MeasurableSet E)(F:X×Y→ℝ)(mf:Measurable F)
    (w:X→ℝ)(v:Y→ℝ)(mw:Measurable w)(mv:Measurable v)(iw:Integrable w μ)(iv:Integrable v ν)
    (pw:∀x,0≤w x)(pv:∀y,0≤v y){L e c:ℝ}(lp:0≤L)(ep:0≤e)(cp:0<c)
    (fit1:∀ᵐx ∂μ,RankChart ν ((Prod.mk x) ⁻¹' E) (fun y=>F (x,y)) L e c)
    (fit2:∀ᵐy ∂ν,RankChart μ ((fun x=>(x,y)) ⁻¹' E) (fun x=>F (x,y)) L e c):
    (μ.prod ν).real (E∩{z| |F z|≤w z.1+v z.2})≤
      2*(2*L+2/c)*((∫x,w x ∂μ)+(∫y,v y ∂ν))+4*e:=by
  let S:=E∩{z| |F z|≤2*w z.1}
  let T:=Prod.swap ⁻¹' E ∩{z:Y×X| |F z.swap|≤2*v z.1}
  have mt:MeasurableSet T:=(measurable_swap mE).inter (measurableSet_le (mf.comp measurable_swap).abs (measurable_const.mul (mv.comp measurable_fst)))
  have sub:E∩{z| |F z|≤w z.1+v z.2}⊆S∪Prod.swap ⁻¹' T:=by
    rintro ⟨x,y⟩ ⟨g,h⟩;change |F (x,y)|≤w x+v y at h
    rcases le_total (w x) (v y) with a|a
    · right;exact ⟨g,show |F (x,y)|≤2*v y by linarith⟩
    · left;exact ⟨g,show |F (x,y)|≤2*w x by linarith⟩
  have z:= (measureReal_mono (μ:=μ.prod ν) sub).trans (measureReal_union_le ..)
  have sw:(μ.prod ν).real (Prod.swap ⁻¹' T)=(ν.prod μ).real T:=by
    simp only [measureReal_def];rw [←Measure.map_apply measurable_swap mt,Measure.prod_swap]
  rw [sw] at z
  have x:=partial_strip μ ν E mE F mf w mw iw pw lp ep cp fit1
  have y:=partial_strip ν μ (Prod.swap ⁻¹' E) (measurable_swap mE) (F∘Prod.swap) (mf.comp measurable_swap) v mv iv pv lp ep cp fit2
  change (μ.prod ν).real S≤_ at x
  change (ν.prod μ).real T≤_ at y
  linarith only [z,x,y]
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.two_fold_rank_crossing
