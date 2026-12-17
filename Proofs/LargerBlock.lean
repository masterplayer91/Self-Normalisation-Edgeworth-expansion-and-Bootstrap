import BoxFace
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoBlockFace
open PolynomialBandShift

/-- Independent blocks with bounded densities yield O(w) with no spatial
Fourier weights. Split by the larger nuisance block before integration. -/
theorem larger_block {k:ℕ}(P:Measure (V k×ℝ)) [IsProbabilityMeasure P]
    (M:ℝ)(M0:0≤M)(dom:P≤ENNReal.ofReal M • ((volume:Measure (V k)).prod volume))
    (mom:Integrable (fun x:V k×ℝ=>(2*‖x.1‖)^k) P)
    (b:V k→ℝ→ℝ)(σ l w a:ℝ)(hl:0≤l)(hs:l<σ)(hw:0≤w)
    (hb:Measurable (Function.uncurry b))(lip:∀y x t,|b y x-b y t|≤l*|x-t|):
    (P.prod P).real {q:(V k×ℝ)×(V k×ℝ)|
      |σ*(q.1.2+q.2.2)+a-b (q.1.1+q.2.1) (q.1.2+q.2.2)|≤w}
     ≤2*(M*(4*w/(σ-l)))*∫x,(2*‖x.1‖)^k ∂P:=by
  let D:=fun x y:(V k×ℝ)=>σ*(x.2+y.2)+a-b (x.1+y.1) (x.2+y.2)
  let S:={q:((V k×ℝ)×(V k×ℝ)) | ‖q.2.1‖≤‖q.1.1‖ ∧ |D q.1 q.2|≤w}
  have mS:MeasurableSet S:=by
    have v:Measurable (fun q:((V k×ℝ)×(V k×ℝ))=>(q.1.1+q.2.1,q.1.2+q.2.2)):=by fun_prop
    have bv:=hb.comp v
    change MeasurableSet {q:((V k×ℝ)×(V k×ℝ))|‖q.2.1‖≤‖q.1.1‖ ∧ |σ*(q.1.2+q.2.2)+a-(Function.uncurry b) (q.1.1+q.2.1,q.1.2+q.2.2)|≤w}
    exact (measurableSet_le (measurable_fst.comp measurable_snd).norm (measurable_fst.comp measurable_fst).norm).inter (measurableSet_le
       (continuous_abs.measurable.comp ((by fun_prop : Measurable (fun q:((V k×ℝ)×(V k×ℝ))=>σ*(q.1.2+q.2.2)+a)).sub bv)) measurable_const)
  have cost (x:(V k×ℝ)): P.real ((Prod.mk x)⁻¹' S)≤ M*(4*w/(σ-l))*(2*‖x.1‖)^k:=by
    let B:=Metric.closedBall (0:V k) ‖x.1‖
    let gx:=fun v:V k=>fun t:ℝ=>b (x.1+v) (x.2+t)
    have mg:Measurable (Function.uncurry gx):=hb.comp (by fun_prop : Measurable (fun z:(V k×ℝ)=>(x.1+z.1,x.2+z.2)))
    have li(y:V k)(s t:ℝ):|gx y s-gx y t|≤l*|s-t|:=by
      simpa [gx] using lip (x.1+y) (x.2+s) (x.2+t)
    let W:={z:(V k×ℝ)|z.1∈B ∧ |σ*z.2+(σ*x.2+a)-gx z.1 z.2|≤w}
    have eqn:(Prod.mk x)⁻¹' S=W:=by
      ext z;change (‖z.1‖≤‖x.1‖ ∧ |D x z|≤w)↔_
      simp only [W,B,Metric.mem_closedBall,dist_zero_right,mem_setOf_eq,gx,D,mul_add]
      congr 2 <;>ring
    rw [eqn]
    have wdom:((volume:Measure (V k)).prod volume) W≤ENNReal.ofReal (4*w/(σ-l))*volume B:=
      box_face volume B Metric.isClosed_closedBall.measurableSet (fun _=>σ*x.2+a) gx σ l w hl hs hw measurable_const mg li
    have all:P W≤ENNReal.ofReal M*(ENNReal.ofReal (4*w/(σ-l))*volume B):=
      (dom W).trans (mul_le_mul_left' wdom (ENNReal.ofReal M))
    rw [show volume B=ENNReal.ofReal ((2*‖x.1‖)^k) by simpa [B] using Real.volume_pi_closedBall (0:V k) (norm_nonneg x.1)] at all
    have sl0:0<σ-l:=sub_pos.mpr hs
    rw [←ENNReal.ofReal_mul (by positivity : 0≤4*w/(σ-l)),←ENNReal.ofReal_mul M0] at all
    have np:0≤M*(4*w/(σ-l)*(2*‖x.1‖)^k):=by positivity
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top all).trans_eq (ENNReal.toReal_ofReal np)).trans_eq (by ring)
  obtain ⟨iS,eqn⟩:=EmpiricalActual.slice_integral P S mS
  let C:=M*(4*w/(σ-l))
  have one:(P.prod P).real S≤C*∫x,(2*‖x.1‖)^k ∂P:=by
    rw [eqn,←integral_const_mul];exact integral_mono iS (mom.const_mul C) cost
  have swap:(P.prod P).real (Prod.swap⁻¹' S)=(P.prod P).real S:=by
    simp only [measureReal_def];rw [←Measure.map_apply measurable_swap mS,Measure.prod_swap]
  have inc:{q:((V k×ℝ)×(V k×ℝ)) | |D q.1 q.2|≤w}⊆S∪Prod.swap⁻¹' S:=by
    rintro ⟨x,y⟩ h
    rcases le_total ‖y.1‖ ‖x.1‖ with le|le
    · exact Or.inl ⟨le,h⟩
    · exact Or.inr ⟨le,by simpa [D,add_comm] using h⟩
  exact (measureReal_mono inc).trans ((measureReal_union_le ..).trans (by rw [swap];dsimp [C] at one;linarith))
end SelfNormalized.TwoBlockFace
