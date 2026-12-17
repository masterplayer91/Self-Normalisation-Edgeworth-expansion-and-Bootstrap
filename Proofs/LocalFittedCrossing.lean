import BlockQuadraticMarks
import FixedNativeFaces
open MeasureTheory ProbabilityTheory Finset Set Real
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion
variable {Ω:Type*}[MeasurableSpace Ω]

private theorem bad_on_half {X:Type*}[MeasurableSpace X](P:Measure X)[IsProbabilityMeasure P]
    (f:X→ℝ)(fi:Integrable f P)(fp:∀x,0≤f x){r:ℝ}(rp:0<r):
    P.real {x|r≤f x}≤(∫x,f x ∂P)/r:=by
  apply (le_div_iff₀ rp).2;rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all P fp) fi r

/-- From a local Taylor estimate to the actual fitted-vs-affine crossing:
no regularity of the fitted cutoff off the good scatter neighborhood is
needed. Arbitrary data-dependent additional widths, including quantile fit,
are allowed whenever they split across the two independent half samples. -/
theorem local_mark_crossing {b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀{k m l:ℕ}(hm:0<m)(hl:0<l)(h R:ℝ)(f:Ω→ℝ)(fm:Measurable f)(Y:Ω→V k),
    ∀(ym:Measurable Y)(yi:∀j,MemLp (fun x=>Y x j) 2 μ)(yc:∀j,∫x,Y x j ∂μ=0)
    (a H δ:ℝ)(E:Set ((Fin m→Ω)×(Fin l→Ω)))(wx:(Fin m→Ω)→ℝ)(wy:(Fin l→Ω)→ℝ),
    let P:=Measure.pi (fun _:Fin m=>μ);let Q:=Measure.pi (fun _:Fin l=>μ)
    let V:=h^4*((m:ℝ)+l)*∑j,∫x,(Y x j)^2 ∂μ
    0≤H→0<δ→(1/2≤h*sqrt (m:ℝ))→(1/2≤h*sqrt (l:ℝ))→2*b≤R→(m:ℝ)^2≤2*R→(l:ℝ)^2≤2*R→
    (∀t:ℝ,b≤|t|→|t|≤R→‖Cramer.phi μ (fun y=>t*f y)‖≤ρ)→
    Measurable wx→Measurable wy→Integrable wx P→Integrable wy Q→(∀x,0≤wx x)→(∀y,0≤wy y)→
    (∀x y,(x,y)∈E→
      let e:=∑j,(blockMark h Y x j+blockMark h Y y j)^2
      e≤δ^2→ |h*(∑i,f (x i))+h*(∑i,f (y i))-a|≤H*e+wx x+wy y)→
    (P.prod Q).real E≤4*V/δ^2+2*C*(2*H*V+(∫x,wx x ∂P)+(∫y,wy y ∂Q)+(m:ℝ)⁻¹+(l:ℝ)⁻¹):=by
  obtain ⟨C,cp,uc⟩:=block_scaled_strip bp r0 r1
  refine ⟨C,cp,?_⟩
  intro Ω _ μ _ k m l hm hl h R f fm Y ym yi yc a H δ E wx wy P Q V hp dp ms ls bR mR lR gap xm ym' xi yi' xp yp incl
  let X:=blockSize h Y (m:=m);let Z:=blockSize h Y (m:=l)
  let u:=fun x=>2*H*X x+wx x;let v:=fun y=>2*H*Z y+wy y
  obtain ⟨mX,iX,vX⟩:=blockSize_moments μ h Y ym yi yc m hm
  obtain ⟨mZ,iZ,vZ⟩:=blockSize_moments μ h Y ym yi yc l hl
  change (∫x,X x ∂P)=_ at vX;change (∫y,Z y ∂Q)=_ at vZ
  have xpZ(x):0≤X x:=sum_nonneg (fun _ _=>sq_nonneg _)
  have ypZ(y):0≤Z y:=sum_nonneg (fun _ _=>sq_nonneg _)
  have up(x):0≤u x:=add_nonneg (mul_nonneg (by positivity) (xpZ x)) (xp x)
  have vp(y):0≤v y:=add_nonneg (mul_nonneg (by positivity) (ypZ y)) (yp y)
  have mu:Measurable u:=(mX.const_mul _).add xm
  have mv:Measurable v:=(mZ.const_mul _).add ym'
  have iu:Integrable u P:=(iX.const_mul _).add xi
  have iv:Integrable v Q:=(iZ.const_mul _).add yi'
  let Bx:={x|δ^2/4≤X x};let By:={y|δ^2/4≤Z y}
  let A:={z:(Fin m→Ω)×(Fin l→Ω)| |h*(∑i,f (z.1 i))+h*(∑i,f (z.2 i))-a|≤u z.1+v z.2}
  have ss:E⊆(Prod.fst ⁻¹' Bx ∪ Prod.snd ⁻¹' By) ∪ A:=by
    rintro ⟨x,y⟩ ex
    by_cases Xbad:δ^2/4≤X x
    · exact Or.inl (Or.inl Xbad)
    by_cases Ybad:δ^2/4≤Z y
    · exact Or.inl (Or.inr Ybad)
    apply Or.inr
    have norm:=sum_mark_sq h Y x y
    change _≤2*(X x+Z y) at norm
    have gr: (∑j,(blockMark h Y x j+blockMark h Y y j)^2)≤δ^2:=by linarith
    have raw:=incl x y ex gr
    change _≤u x+v y;dsimp [u,v]
    nlinarith only [raw,mul_le_mul_of_nonneg_left norm hp]
  have halfX: (P.prod Q).real (Prod.fst ⁻¹' Bx)=P.real Bx:=by
    have p:MeasurePreserving Prod.fst (P.prod Q) P:=⟨measurable_fst,by simp⟩
    exact p.measureReal_preimage (measurableSet_le measurable_const mX).nullMeasurableSet
  have halfY: (P.prod Q).real (Prod.snd ⁻¹' By)=Q.real By:=by
    have p:MeasurePreserving Prod.snd (P.prod Q) Q:=⟨measurable_snd,by simp⟩
    exact p.measureReal_preimage (measurableSet_le measurable_const mZ).nullMeasurableSet
  have eX:=bad_on_half P X iX xpZ (show 0<δ^2/4 by positivity)
  have eY:=bad_on_half Q Z iZ ypZ (show 0<δ^2/4 by positivity)
  have strip:=uc μ m l hm hl h R f fm u v a ms ls bR mR lR gap mu mv iu iv up vp
  have z:(∫x,X x ∂P)+(∫y,Z y ∂Q)=V:=by rw [vX,vZ];dsimp [V];ring
  have ev: (∫x,u x ∂P)+(∫y,v y ∂Q)=2*H*V+(∫x,wx x ∂P)+(∫y,wy y ∂Q):=by
    dsimp [u,v];rw [integral_add (iX.const_mul _) xi,integral_add (iZ.const_mul _) yi',integral_const_mul,integral_const_mul]
    rw [←z];ring
  rw [ev] at strip
  apply (measureReal_mono ss).trans ((measureReal_union_le ..).trans ?_)
  apply (add_le_add (measureReal_union_le ..) strip).trans
  rw [halfX,halfY]
  apply add_le_add_right
  apply (add_le_add eX eY).trans_eq;rw [←z];ring

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.local_mark_crossing
