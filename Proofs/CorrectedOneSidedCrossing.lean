import CorrectedFace
import LocalFittedCrossing
open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification EmpiricalCube ShiftedInversion
variable {Ω:Type*}[MeasurableSpace Ω]

theorem mark_block_eq {k m:ℕ}(h:ℝ)(Y:Ω→Vec k)(x:Fin m→Ω):blockMark h Y x = h^2 • ∑i,Y (x i):=by
  ext j;simp [blockMark,Finset.sum_apply,smul_eq_mul]

theorem packed_energy {k:ℕ}(v:Vec k):‖v‖^2≤∑j,(v j)^2:=by
  let V:=∑j,(v j)^2
  have vp:0≤V:=sum_nonneg fun _ _=>sq_nonneg _
  apply le_trans _ (sq_sqrt vp).le;apply pow_le_pow_left₀ (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg V)).2; intro i
  apply le_sqrt_of_sq_le;rw [Real.norm_eq_abs,sq_abs];exact single_le_sum (fun j _=>sq_nonneg (v j)) (mem_univ i)

private theorem decision (s:Bool)(u c z a:ℝ)
    (neq:(WildFourier.face s c u ∧ ¬WildFourier.face s a z) ∨ (WildFourier.face s a z ∧ ¬WildFourier.face s c u)):
    |z-a|≤|c-u+(z-a)|:=by
  cases s <;>simp only [WildFourier.face,Bool.false_eq_true,if_false,if_true,not_le,not_lt] at neq <;>
    rcases neq with ⟨d,e⟩|⟨d,e⟩ <;>rw [abs_le] <;>constructor <;>
    linarith [le_abs_self (c-u+(z-a)),neg_le_abs (c-u+(z-a))]

/-- One-sided random empirical or calibrated cutoff vs the affine law.
The tested numerator and all cutoff statistics use exactly the same iid rows.
The two extra widths allow the error of fitting a genuinely sampled quantile. -/
theorem corrected_one_sided_crossing (p:ℕ){κ K η B W H b ρ:ℝ}(kp:0<κ)(Kp:0<K)(et:0<η)(eu:η≤1/2)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1)(second:Bool)(j:Fin (p+1)):
    ∃d J C:ℝ,0<d ∧ 0≤J ∧ 0<C ∧ ∀q∈faceCenters (p+1) κ K η B W H,
    ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]{k m l:ℕ}(hm:0<m)(hl:0<l)
      (h R:ℝ)(X:Ω→ℝ)(xm:Measurable X)(Y:Ω→Vec k)(ym:Measurable Y)
      (yi:∀i,MemLp (fun x=>Y x i) 2 μ)(yc:∀i,∫x,Y x i ∂μ=0)
      (U:Vec k→L[ℝ](Whole (p+1))),‖U‖≤1→
    let L:=(fderiv ℝ (correctedFace second j) q).comp U
    let f:=fun z=>X z-h*L (Y z)
    let a:=correctedFace second j q
    let e:=fun (x:Fin m→Ω)(y:Fin l→Ω)=>blockMark h Y x+blockMark h Y y
    let G:=fun (x:Fin m→Ω)(y:Fin l→Ω)=>correctedFace second j (q+U (e x y))
    let P:=Measure.pi (fun _:Fin m=>μ);let Q:=Measure.pi (fun _:Fin l=>μ)
    let v:=h^4*((m:ℝ)+l)*∑i,∫z,(Y z i)^2 ∂μ
    (1/2≤h*sqrt (m:ℝ))→(1/2≤h*sqrt (l:ℝ))→2*b≤R→(m:ℝ)^2≤2*R→(l:ℝ)^2≤2*R→
    (∀t:ℝ,b≤|t|→|t|≤R→‖Cramer.phi μ (fun y=>t*f y)‖≤ρ)→
    ∀(strict:Bool)(cut:(Fin m→Ω)×(Fin l→Ω)→ℝ)(wx:(Fin m→Ω)→ℝ)(wy:(Fin l→Ω)→ℝ),
    Measurable wx→Measurable wy→Integrable wx P→Integrable wy Q→(∀x,0≤wx x)→(∀y,0≤wy y)→
    (∀x y,(∑i,(e x y i)^2)≤d^2→|cut (x,y)-G x y|≤wx x+wy y)→
    (P.prod Q).real ({w|WildFourier.face strict (cut w) (h*(∑i,X (w.1 i))+h*(∑i,X (w.2 i)))}∆
       {w|WildFourier.face strict a (h*(∑i,f (w.1 i))+h*(∑i,f (w.2 i)))})≤
      4*v/d^2+2*C*(2*J*v+(∫x,wx x ∂P)+(∫y,wy y ∂Q)+(m:ℝ)⁻¹+(l:ℝ)⁻¹):=by
  obtain ⟨d,J,dp,Jp,taylor⟩:=corrected_taylor p (B:=B) (W:=W) (H:=H) kp Kp et eu second j
  obtain ⟨C,Cp,strip⟩:=local_mark_crossing bp r0 r1
  refine ⟨d,J,C,dp,Jp,Cp,?_⟩
  intro q qc Ω _ μ _ k m l hm hl h R X xm Y ym yi yc U ub L f a e G P Q v hm' hl' bR mr lr ch strict cut wx wy wm vm wi vi wp vp cap
  have fm:Measurable f:=xm.sub (measurable_const.mul (L.continuous.measurable.comp ym))
  apply strip μ hm hl h R f fm Y ym yi yc a J d _ wx wy Jp dp hm' hl' bR mr lr ch wm vm wi vi wp vp
  intro x y neq Eenergy sq
  let u:=h*(∑i,X (x i))+h*(∑i,X (y i))
  let z:=h*(∑i,f (x i))+h*(∑i,f (y i))
  have ub1:‖U (e x y)‖≤‖e x y‖:=(U.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ub)
  have e2:= (pow_le_pow_left₀ (norm_nonneg _) ub1 2).trans (packed_energy (e x y))
  have dl:‖U (e x y)‖≤d:=by nlinarith only [e2.trans sq,dp,norm_nonneg (U (e x y))]
  have est:|G x y-a-L (e x y)|≤J*‖U (e x y)‖^2:=(taylor q qc).2 _ dl
  have algebra:z=u-L (e x y):=by
    dsimp only [z,u,e,f]
    simp only [sum_sub_distrib,←mul_sum,mark_block_eq,map_add,map_smul,map_sum,smul_eq_mul];ring
  have near:=decision strict u (cut (x,y)) z a neq
  change |z-a|≤J*(∑i,(e x y i)^2)+wx x+wy y
  have eq:cut (x,y)-u+(z-a)=(cut (x,y)-G x y)+(G x y-a-L (e x y)):=by rw [algebra];ring
  rw [eq] at near
  have sum:=near.trans ((abs_add_le ..).trans (add_le_add (cap x y sq) est))
  linarith only [sum,mul_le_mul_of_nonneg_left e2 Jp]
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.corrected_one_sided_crossing
