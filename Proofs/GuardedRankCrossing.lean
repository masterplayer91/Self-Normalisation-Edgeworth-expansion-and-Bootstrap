import PhysicalRankCrossing
open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification EmpiricalCube

theorem guarded_rank_crossing (p:ℕ){κ K η B W H b ρ:ℝ}(kp:0<κ)(Kp:0<K)(et:0<η)(eu:η≤1/2)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1)(second:Bool)(j:Fin (p+1)):
    ∃d C:ℝ,0<d ∧ 0<C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1)),
       Measurable X→Integrable (fun x=>‖X x‖^4) μ→∀{m l:ℕ},0<m→0<l→∀(a h R:ℝ),0<h→h^2*((m:ℝ)+l)=1→
      (1/2≤h*sqrt (m:ℝ))→(1/2≤h*sqrt (l:ℝ))→2*b≤R→(m:ℝ)^2≤2*R→(l:ℝ)^2≤2*R→
      let q:=populationFace μ X a h
      let Y:=centeredFaceCell μ X h
      let L:=(fderiv ℝ (correctedFace second j) q).comp faceLoad
      let f:=fun v=>X v j-h*L (Y v)
      let a₀:=correctedFace second j q
      let P:=Measure.pi (fun _:Fin m=>μ);let Q:=Measure.pi (fun _:Fin l=>μ)
      q∈faceCenters (p+1) κ K η B W H →
      (∀t:ℝ,b≤|t|→|t|≤R→‖Cramer.phi μ (fun y=>t*f y)‖≤ρ)→
      ∀(bad:Set ((Fin m→Ω)×(Fin l→Ω)))(strict:Bool)(cut:(Fin m→Ω)×(Fin l→Ω)→ℝ)(wx:(Fin m→Ω)→ℝ)(wy:(Fin l→Ω)→ℝ),
      Measurable wx→Measurable wy→Integrable wx P→Integrable wy Q→(∀x,0≤wx x)→(∀y,0≤wy y)→
      (∀x y,(x,y)∉bad→x∉oversize X h→y∉oversize X h→(∑i,(blockMark h Y x i+blockMark h Y y i)^2)≤d^2→
        |cut (x,y)-correctedFace second j (foldFace false X a h x y)|≤wx x+wy y)→
      (P.prod Q).real ({w|WildFourier.face strict (cut w) (h*(∑i,X (w.1 i) j)+h*(∑i,X (w.2 i) j))}∆
       {w|WildFourier.face strict a₀ (h*(∑i,f (w.1 i))+h*(∑i,f (w.2 i)))})≤
      (P.prod Q).real bad+C*(h^2*(1+∫x,‖X x‖^4 ∂μ)+(∫x,wx x ∂P)+(∫y,wy y ∂Q)):=by
  classical
  obtain ⟨d,C,dp,cp,go⟩:=physical_rank_crossing p (κ:=κ) (K:=K) (η:=η) (B:=B) (W:=W) (H:=H) kp Kp et eu bp r0 r1 second j
  refine ⟨d,C,dp,cp,?_⟩
  intro Ω _ μ _ X xm mom m l hm hl a h R hp sc cm cl br mr lr q Y L f a₀ P Q qc freq bad strict cut wx wy wm vm wi vi wp vp cap
  let surrogate:=fun w:(Fin m→Ω)×(Fin l→Ω)=>if w∈bad then correctedFace second j (foldFace false X a h w.1 w.2) else cut w
  have v:=go μ X xm mom hm hl a h R hp sc cm cl br mr lr qc freq strict surrogate wx wy wm vm wi vi wp vp (by
    intro x y hx hy size;by_cases b:(x,y)∈bad
    · simp only [surrogate,b,if_true,sub_self,abs_zero];exact add_nonneg (wp _) (vp _)
    · simpa [surrogate,b] using cap x y b hx hy size)
  let A:=fun (c:(Fin m→Ω)×(Fin l→Ω)→ℝ)=>{w:(Fin m→Ω)×(Fin l→Ω)|WildFourier.face strict (c w) (h*(∑i,X (w.1 i) j)+h*(∑i,X (w.2 i) j))}
  let B':={w:(Fin m→Ω)×(Fin l→Ω)|WildFourier.face strict a₀ (h*(∑i,f (w.1 i))+h*(∑i,f (w.2 i)))}
  have sub:A cut ∆ B'⊆bad∪(A surrogate ∆ B'):=by
    intro w hw;by_cases wb:w∈bad
    · exact Or.inl wb
    · right;simpa only [Set.mem_symmDiff,A,Set.mem_setOf_eq,surrogate,wb,if_false] using hw
  apply (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add_left v _))
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.guarded_rank_crossing
