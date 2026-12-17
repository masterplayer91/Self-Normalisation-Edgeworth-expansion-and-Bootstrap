import CorrectedPhysicalInputs
open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification EmpiricalCube

private theorem half_inv {h:ℝ}{n:ℕ}(hn:0<n)(hr:1/2≤h*sqrt (n:ℝ)):(n:ℝ)⁻¹≤4*h^2:=by
  have np:0<(n:ℝ):=by exact_mod_cast hn
  rw [←one_div,div_le_iff₀ np]
  have hh:=pow_le_pow_left₀ (by norm_num:0≤(1/2:ℝ)) hr 2
  rw [mul_pow,sq_sqrt np.le] at hh;nlinarith only [hh]

/-- A fourth-moment crossing theorem for the actual first through third
sample moments. The cutoff can use the same observations as the numerator.
It is exact for the two analytical corrected thresholds (set both widths
to zero), and gives separate integrated costs for empirical rank inversion. -/
theorem physical_rank_crossing (p:ℕ){κ K η B W H b ρ:ℝ}(kp:0<κ)(Kp:0<K)(et:0<η)(eu:η≤1/2)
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
      ∀(strict:Bool)(cut:(Fin m→Ω)×(Fin l→Ω)→ℝ)(wx:(Fin m→Ω)→ℝ)(wy:(Fin l→Ω)→ℝ),
      Measurable wx→Measurable wy→Integrable wx P→Integrable wy Q→(∀x,0≤wx x)→(∀y,0≤wy y)→
      (∀x y,x∉oversize X h→y∉oversize X h→(∑i,(blockMark h Y x i+blockMark h Y y i)^2)≤d^2→
        |cut (x,y)-correctedFace second j (foldFace false X a h x y)|≤wx x+wy y)→
      (P.prod Q).real ({w|WildFourier.face strict (cut w) (h*(∑i,X (w.1 i) j)+h*(∑i,X (w.2 i) j))}∆
       {w|WildFourier.face strict a₀ (h*(∑i,f (w.1 i))+h*(∑i,f (w.2 i)))})≤
      C*(h^2*(1+∫x,‖X x‖^4 ∂μ)+(∫x,wx x ∂P)+(∫y,wy y ∂Q)):=by
  classical
  obtain ⟨d,J,D,dp,jp,cp,work⟩:=corrected_one_sided_crossing p (κ:=κ) (K:=K) (η:=η) (B:=B) (W:=W) (H:=H) kp Kp et eu bp r0 r1 second j
  let I:ℝ:=2*(faceCount (p+1):ℝ)
  have i0:0≤I:=by dsimp [I];positivity
  let C:=1+4*I/d^2+2*D*(2*J*I+8)+2*D
  refine ⟨d,C,dp,(by dsimp [C];positivity),?_⟩
  intro Ω _ μ _ X xm mom m l hm hl a h R hp sc um ul br mr lr q Y L f a₀ P Q qc freq strict cut wx wy wm vm wi vi wp vp cap
  let M:=∫x,‖X x‖^4 ∂μ
  have m0:0≤M:=integral_nonneg fun _=>by positivity
  let good:=fun w:(Fin m→Ω)×(Fin l→Ω)=>w.1∉oversize X h ∧ w.2∉oversize X h
  let c':=fun w:(Fin m→Ω)×(Fin l→Ω)=>if good w then cut w else correctedFace second j (foldFace true X a h w.1 w.2)
  obtain ⟨ym,yi,yc,load⟩:=capped_face_moments μ X xm mom hp.le
  have me:=work q qc μ hm hl h R (fun v=>X v j) ((measurable_pi_apply j).comp xm) Y ym yi yc faceLoad (faceLoad_norm _) um ul br mr lr freq strict c' wx wy wm vm wi vi wp vp (by
    intro x y sq
    change |c' (x,y)-correctedFace second j (populationFace μ X a h+faceLoad (blockMark h (centeredFaceCell μ X h) x+blockMark h (centeredFaceCell μ X h) y))|≤_
    rw [actual_capped_state μ X a h x y sc]
    by_cases ok:good (x,y)
    · simp only [c',ok,if_true];rw [capped_is_raw _ _ _ x y ok.1 ok.2]
      exact cap x y ok.1 ok.2 sq
    · simp only [c',ok,if_false,sub_self,abs_zero];exact add_nonneg (wp _) (vp _))
  let A:=fun (u:(Fin m→Ω)×(Fin l→Ω)→ℝ)=>{w:(Fin m→Ω)×(Fin l→Ω)|WildFourier.face strict (u w) (h*(∑i,X (w.1 i) j)+h*(∑i,X (w.2 i) j))}
  let B':={w:(Fin m→Ω)×(Fin l→Ω)|WildFourier.face strict a₀ (h*(∑i,f (w.1 i))+h*(∑i,f (w.2 i)))}
  let E:=(Prod.fst ⁻¹' (oversize (n:=m) X h))∪(Prod.snd ⁻¹' (oversize (n:=l) X h))
  have incl:A cut ∆ B'⊆(A c' ∆ B')∪E:=by
    intro w hw;by_cases g:good w
    · left
      have eq:c' w=cut w:=if_pos g
      simpa only [Set.mem_symmDiff,A,Set.mem_setOf_eq,eq] using hw
    · right;by_cases hx:w.1∈oversize X h
      · exact Or.inl hx
      · exact Or.inr (by_contra (fun hy=>g ⟨hx,hy⟩))
  have fst:MeasurePreserving Prod.fst (P.prod Q) P:=⟨measurable_fst,by simp⟩
  have snd:MeasurePreserving Prod.snd (P.prod Q) Q:=⟨measurable_snd,by simp⟩
  have bad:(P.prod Q).real E≤h^2*M:=by
    apply (measureReal_union_le ..).trans
    rw [fst.measureReal_preimage (oversize_meas X xm h).nullMeasurableSet,snd.measureReal_preimage (oversize_meas X xm h).nullMeasurableSet]
    apply (add_le_add (oversize_fourth μ X xm mom hp.le) (oversize_fourth μ X xm mom hp.le)).trans_eq
    change (m:ℝ)*h^4*M+l*h^4*M=h^2*M
    calc _= (h^2*((m:ℝ)+l))*(h^2*M):=by ring
         _=_:=by rw [sc,one_mul]
  let V:=h^4*((m:ℝ)+l)*(∑i,∫x,(Y x i)^2 ∂μ)
  let base:=h^2*(1+M)
  have base0:0≤base:=by dsimp [base];positivity
  have hh:h^2≤base:=by dsimp [base];nlinarith only [mul_nonneg (sq_nonneg h) m0]
  have Vb:V≤I*base:=by
    change h^4*((m:ℝ)+l)*_≤_
    rw [show h^4*((m:ℝ)+l)=h^2 by calc _=h^2*(h^2*((m:ℝ)+l)):=by ring
                                        _=_:=by rw [sc,mul_one]]
    apply (mul_le_mul_of_nonneg_left load (sq_nonneg _)).trans_eq;dsimp only [I,base,M];ring
  have wx0:0≤∫x,wx x ∂P:=integral_nonneg wp
  have wy0:0≤∫y,wy y ∂Q:=integral_nonneg vp
  change (P.prod Q).real (A cut ∆ B')≤C*(base+_+_)
  apply (measureReal_mono incl).trans ((measureReal_union_le ..).trans ((add_le_add me bad).trans ?_))
  change 4*V/d^2+2*D*(2*J*V+(∫x,wx x ∂P)+(∫x,wy x ∂Q)+(m:ℝ)⁻¹+(l:ℝ)⁻¹)+h^2*M≤_
  have v₁:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Vb (by norm_num:0≤(4:ℝ))) (sq_nonneg d)
  have vv:2*J*V≤2*J*(I*base):=mul_le_mul_of_nonneg_left Vb (by positivity)
  have u':(m:ℝ)⁻¹≤4*base:=(half_inv hm um).trans (by linarith)
  have v':(l:ℝ)⁻¹≤4*base:=(half_inv hl ul).trans (by linarith)
  have t':h^2*M≤base:=by dsimp [base];linarith [sq_nonneg h]
  let xs:=(∫x,wx x ∂P)+(∫x,wy x ∂Q)
  have xs0:0≤xs:=add_nonneg wx0 wy0
  have comb:2*D*(2*J*V+(∫x,wx x ∂P)+(∫x,wy x ∂Q)+(m:ℝ)⁻¹+(l:ℝ)⁻¹)≤
     2*D*((2*J*I+8)*base+xs):=mul_le_mul_of_nonneg_left (by dsimp [xs];linarith) (by positivity)
  have nn:0≤1+4*I/d^2+2*D*(2*J*I+8):=by positivity
  have v₂:4*V/d^2≤(4*I/d^2)*base:=v₁.trans_eq (by ring)
  calc
    _≤ (4*I/d^2)*base + 2*D*((2*J*I+8)*base+xs) + base:=add_le_add (add_le_add v₂ comb) t'
    _= (1+4*I/d^2+2*D*(2*J*I+8))*base+2*D*xs:=by ring
    _≤ C*(base+xs):=by dsimp only [C];nlinarith only [mul_nonneg nn xs0,mul_nonneg (by positivity:0≤2*D) base0]
    _=_:=by dsimp only [xs];ring
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.physical_rank_crossing
