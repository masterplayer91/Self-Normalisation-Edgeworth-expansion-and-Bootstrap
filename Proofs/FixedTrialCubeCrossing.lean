import PhysicalSubfaceFourier
open MeasureTheory Real Finset Set
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion

/-- The raw conditional CDF requires a *constant trial radius*, whereas the
coverage event requires a *fitted random radius*. This is the constant-radius
curvature comparison on an actual ordered row array in split coordinates. -/
theorem fixed_trial_crossing {b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→ℝ)(xm:Measurable X)(four:MemLp (fun x=>X x^2-1) 2 μ)(sc:∫x,X x^2-1 ∂μ=0)
    {m l:ℕ}(hm:0<m)(hl:0<l)(h R sg t:ℝ)(strict:Bool),
    let P:=Measure.pi (fun _:Fin m=>μ);let Q:=Measure.pi (fun _:Fin l=>μ)
    let f:=fun z=>sg*X z-h*(t/2)*(X z^2-1)
    let u:=fun (x:Fin m→Ω)(y:Fin l→Ω)=>h*(∑i,sg*X (x i))+h*(∑i,sg*X (y i))
    let z:=fun (x:Fin m→Ω)(y:Fin l→Ω)=>h*(∑i,f (x i))+h*(∑i,f (y i))
    let V:=fun (x:Fin m→Ω)(y:Fin l→Ω)=>h^2*((∑i,(X (x i))^2)+(∑i,(X (y i))^2))
    let β:=h^4*((m:ℝ)+l)*(∫x,(X x^2-1)^2 ∂μ)
    (h^2*((m:ℝ)+l)=1)→(1/2≤h*sqrt (m:ℝ))→(1/2≤h*sqrt (l:ℝ))→2*b≤R→(m:ℝ)^2≤2*R→(l:ℝ)^2≤2*R→
    (∀v:ℝ,b≤|v|→|v|≤R→‖Cramer.phi μ (fun y=>v*f y)‖≤ρ)→
    (P.prod Q).real ({w|WildFourier.face strict (t*sqrt (V w.1 w.2)) (u w.1 w.2)}∆{w|WildFourier.face strict t (z w.1 w.2)})≤
      4*β+2*C*(|t| *β+(m:ℝ)⁻¹+(l:ℝ)⁻¹):=by
  obtain ⟨C,cp,cross⟩:=local_mark_crossing bp r0 r1
  refine ⟨C,cp,?_⟩
  intro Ω _ μ _ X xm four sc m l hm hl h R sg t strict P Q f u z V β nh ms ls bR mR lR gap
  let Y:Ω→ShiftedInversion.V 1:=fun x _=>X x^2-1
  have ym:Measurable Y:=by dsimp [Y];fun_prop
  have fm:Measurable f:=by dsimp [f];fun_prop
  let E:={w:(Fin m→Ω)×(Fin l→Ω)|WildFourier.face strict (t*sqrt (V w.1 w.2)) (u w.1 w.2)}∆
    {w:(Fin m→Ω)×(Fin l→Ω)|WildFourier.face strict t (z w.1 w.2)}
  have H:=cross μ hm hl h R f fm Y ym (fun _=>four) (fun _=>sc) t (|t|/2) 1 E (fun _=>0) (fun _=>0)
    (by positivity) (by norm_num) ms ls bR mR lR gap measurable_const measurable_const (integrable_const _) (integrable_const _)
    (fun _=>le_rfl) (fun _=>le_rfl)
  have cost(x:Fin m→Ω)(y:Fin l→Ω)(ev:(x,y)∈E):
      |z x y-t|≤(|t|/2)*(∑j,(blockMark h Y x j+blockMark h Y y j)^2)+0+0:=by
    let B:=V x y
    have Bp:0≤B:=by dsimp [B,V];positivity
    have d: blockMark h Y x 0 + blockMark h Y y 0=B-1:=by
      have n:=nh
      dsimp [B,V,blockMark,Y]
      simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      linarith only [n]
    have e:z x y=u x y-(t/2)*(B-1):=by
      rw [←d];dsimp only [z,f,u,blockMark,Y]
      simp only [sum_sub_distrib,←Finset.mul_sum];ring
    have v: |t*sqrt B-u x y+(z x y-t)|=|t| *|sqrt B-1-(B-1)/2|:=by rw [e,←abs_mul];congr 1;ring
    have dd:|z x y-t|≤|t*sqrt B-u x y+(z x y-t)|:=by
      rcases ev with ⟨g,bad⟩|⟨g,bad⟩ <;>change WildFourier.face strict _ _ at g <;>change ¬ WildFourier.face strict _ _ at bad <;>
        cases strict <;>simp only [WildFourier.face,if_false,if_true,Bool.false_eq_true,not_le,not_lt] at g bad <;>
        change _≤|t*sqrt (V x y)-u x y+(z x y-t)| <;>rw [abs_le] <;>constructor <;>
        linarith [le_abs_self (t*sqrt (V x y)-u x y+(z x y-t)),neg_le_abs (t*sqrt (V x y)-u x y+(z x y-t))]
    rw [v] at dd
    have u:=mul_le_mul_of_nonneg_left (EmpiricalActual.sqrt_error Bp) (abs_nonneg t)
    simp only [Fin.sum_univ_one,d,add_zero]
    linarith only [dd,u]
  have out:=H (fun x y ev _=>cost x y ev)
  simpa [β,Y,Fin.sum_univ_one,show 2*(|t|/2)=|t| by ring] using out
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.fixed_trial_crossing
