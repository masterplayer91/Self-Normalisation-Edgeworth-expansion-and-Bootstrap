import MarkGeometry
open MeasureTheory Real Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.PhysicalTail
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CutProjection SelfNormalized.ScalarMarked SelfNormalized.EndpointVariance

set_option maxHeartbeats 800000
def marked {Ω:Type*} {k l:ℕ} (f g:Ω→ℝ) (t b:ℝ) : Set ((Fin k→Ω)×(Fin l→Ω)) :=
  {z| b≤|rowsum g z.1| ∧ t-t*|rowsum g z.1|≤rowsum f z.1+rowsum f z.2}
/-- Marked scalar moderate-deviation estimate at the required λ=log(ep)D^(5/2),
with the complete relative Gaussian tail. Applies also to thresholds below one. -/
theorem population_mark {q M H bC ρ₀ ρ:ℝ} (hq:3≤q) (hm:0≤M) (H0:0≤H) (b0:0<bC)
    (r0:0≤ρ₀) (rsep:ρ₀<ρ) (r1:ρ<1) (s:ℕ) (hs:2≤s) :
    ∃C:ℝ,0≤C ∧ ∀ᶠ D:ℝ in atTop,∀ {p k l:ℕ} (P:RowLaw p) (j:Fin p) (t b:ℝ) (sym:Bool),
    0<k+l → k+l≤3*l → 0<p → 0≤t → t≤H*sqrt (ell p+D) → 0≤b →
    momentBound P q M → standardRows P → projectedGap P 1 bC ρ₀ →
    (sym=true → q≤4 ∧ ∀i j l,(∫ x:Vec p,x i*x j*x l ∂(P:Measure _))=0) →
    tailScale (k+l) p q≤exp (1-D) → (sym=false → (wScale (k+l) p)^s≤exp (1-D)) →
    let τ:=(D*paperX (k+l) p)⁻¹
    let h:=(sqrt ((k+l:ℕ):ℝ))⁻¹
    let u:=fun y:Vec p=>truncate τ (y j)
    let f:=fun y=>h*u y-h^2*t/2*((u y)^2-1)
    let g:=fun y=>h^2*((u y)^2-1)
    ((array (P:Measure (Vec p)) k).prod (array (P:Measure _) l)).real (marked f g t b) ≤
      C*exp (-(ell p*D^(5/2:ℝ))*b/2)*Deletion.gaussianTail t := by
  have Q:0<q:=by linarith
  have rr:0≤ρ:=r0.trans rsep.le
  have pos:0<1-ρ^2:=by nlinarith [mul_pos (sub_pos.mpr r1) (show 0<1+ρ by linarith)]
  have pos2:0<1-exp (-1):=by linarith [exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0)]
  have wp:0≤windowConstant bC ρ:=by unfold windowConstant;positivity
  have zp:0≤MillsConstant:=le_trans (by positivity) (le_max_left ..)
  let cc:=8*(1-exp (-1))⁻¹*windowConstant bC ρ
  have cp:0≤cc:=by unfold cc;positivity
  refine ⟨cc*MillsConstant,by positivity,?_⟩
  filter_upwards [one_half (A:=4) hq hm (by norm_num) s hs,manuscript_cutoff_growth Q,
    TiltedHalf.face_budget (q:=q) (M:=M) (γ:=1/(2*q)) (by linarith) hm (by positivity) rsep,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*(H+1)^2)] with D main cut face D1 dom
  intro p k l P j t b sym hn block hp t0 tr bp mo st gap third tail cubic τ h u f g
  let n:ℝ:=(k+l:ℕ)
  let a:=max 1 t
  let Λ:=ell p*D^(5/2:ℝ)
  have n1:1≤n:=by dsimp only [n];exact_mod_cast hn
  have np:0<n:=by linarith
  have L1:1≤ell p:=by unfold ell;linarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  have xp:0<paperX (k+l) p:=div_pos (sqrt_pos.mpr (by linarith)) (sqrt_pos.mpr np)
  have Dp:0<D:=by linarith
  have tp:0<τ:=inv_pos.mpr (mul_pos Dp xp)
  have tl:exp (1/(2*q)*D)≤τ:=by
    rw [show 1/(2*q)*D=D/(2*q) by ring];exact cut n _ n1 xp ((population_tail_identity hn hp q).trans_le tail)
  have big:1≤τ:=(one_le_exp (by positivity : 0≤1/(2*q)*D)).trans tl
  have dx:D*paperX (k+l) p≤1:=(one_le_inv₀ (mul_pos Dp xp)).mp big
  have G:=mark_geometry n1 L1 D1 H0 dom t0 tr dx
  obtain ⟨ap,an,ac,ags,tgs,na,nb⟩:=G
  have hh:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have bud:=face j tl hh ags tgs
  have lp:0≤Λ:=by dsimp only [Λ];positivity
  have S:a*t≤Λ:=by change 2*(a*t)≤Λ at ac;nlinarith [mul_nonneg ap.le t0]
  have B:=main P j h a t t Λ b sym hn hp (le_refl (k+l)) (by omega) hh ap S mo st b0 r0 rr r1 gap third tail cubic tp na nb bud
  dsimp only at B
  have ff:cutPhase {j} τ (fun _=>h) (fun _=> -(h^2)*t/2)=f:=by funext z;simp [f,u,cutPhase];ring
  have gg:cutPhase {j} τ (fun _=>0) (fun _=>h^2)=g:=by funext z;simp [g,u,cutPhase]
  rw [ff,gg] at B
  have w:=window_eval (l:=(l:ℝ)) np ap an (by dsimp [n];exact_mod_cast block) b0 rr r1
  let U:=exp (1/2)*((sqrt (2*π))⁻¹*((1/a)*sqrt (π/(l*((1-ρ^2)/8)/(bC^2/h^2))))+exp (-(l*((1-ρ^2)/8)/(bC^2/h^2))*(bC^2/h^2)))
  change U≤windowConstant bC ρ/a at w
  have e: n*((h*a)^2/2)-a*t=a^2/2-a*t:=by change n*((((sqrt n)⁻¹*a)^2)/2)-a*t=_;rw [mul_pow,inv_pow,sq_sqrt np.le];field_simp;ring
  change ((array (P:Measure (Vec p)) k).prod (array (P:Measure _) l)).real (marked f g t b)≤(8*((1-exp (-1))⁻¹*U)*exp (-((Λ-a*t)*b)))*exp (n*((h*a)^2/2)-a*t) at B
  rw [e] at B
  have ex:exp (-((Λ-a*t)*b))≤exp (-Λ*b/2):=by apply exp_le_exp.mpr;change 2*(a*t)≤Λ at ac;nlinarith only [mul_le_mul_of_nonneg_right ac bp]
  apply B.trans
  have up:0≤U:=by dsimp [U];positivity
  calc _ ≤ (8*((1-exp (-1))⁻¹*(windowConstant bC ρ/a))*exp (-Λ*b/2))*exp (a^2/2-a*t) := by gcongr
       _ = cc*exp (-Λ*b/2)*(exp (a^2/2-a*t)/a) := by dsimp [cc];ring
       _ ≤ cc*exp (-Λ*b/2)*(MillsConstant*Deletion.gaussianTail t) := by gcongr;exact all_mills t0
       _ = _ := by ring
end SelfNormalized.PhysicalTail
end
