import AdaptiveRestoreStrip
import AdaptiveSplit
import AdaptiveWindow
open MeasureTheory Real Filter Set
open scoped ENNReal BigOperators symmDiff
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open CutProjection ScalarMarked Specification Experiments EndpointVariance PhysicalTail
set_option maxHeartbeats 900000
/-- Explicit adaptive discrepancy for the true truncated self-normalized statistic
and the tangent statistic on the very same array, with either endpoint convention.
Every input other than the row moment/Cramér conditions is scalar arithmetic. -/
theorem adaptive_tangent {q M b ρ₀ ρ:ℝ} (hq:3≤q) (q4:q≤4) (M0:0≤M) (bp:0<b)
    (rn:0≤ρ₀) (rg:ρ₀<ρ) (r1:ρ<1):
    ∃ K C:ℝ,0<K ∧ 0<C ∧ ∀ᶠ τ:ℝ in atTop,∀ {p:ℕ} (P:RowLaw p) (j:Fin p) (k l:ℕ)
    (r a x h:ℝ) (weak:Bool),0<k → 0<l → k+l≤3*k → k+l≤3*l →
    ((k+l:ℕ):ℝ)*r^2=1 → 0<r → 0≤x → 0≤a → a≤h → x≤h → 0<h → r*h*τ=1 →
    momentBound P q M → standardRows P → projectedGap P 1 b ρ₀ →
    let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
    let m:ℝ:=k+l
    let e:=m*(K*τ^(-q))
    let w:=m*(4*|γ|/τ^3)
    let E:=4*(2*exp 1*e+w^2)
    let u:=fun y:Vec p=>truncate τ (y j)
    let f:=fun y=>r*u y-r^2*x/2*(u y^2-1)
    e≤1 → w≤1 →
    (array (P:Measure (Vec p)) (k+l)).real
      ({z|exceed weak x (Deletion.root (fun i=>u (z i)))} ∆ {z|exceed weak x (rowsum f z)}) ≤
      2*exp (a^2/2-a*x)*C*(2*x*(4*E/(h^2)^2)+exp (-(m*((1-ρ^2)/8)/3))*(2*(3+2*exp 1))):=by
  obtain ⟨K,Kp,KS⟩:=physical_sources hq q4 M0
  obtain ⟨C,Cp,CW⟩:=adaptive_window (by linarith : 2≤q) M0 bp rn rg r1
  refine ⟨K,C,Kp,Cp,?_⟩
  filter_upwards [KS,CW,eventually_ge_atTop (1:ℝ)] with τ hs hw ht
  intro p P j k l r a x h weak kp lp bk bl norm rp xn an ah xh hp size mom std gap γ m e w E u f es ws
  have tp:0<τ:=by linarith
  let g:=fun y:Vec p=>r^2*(u y^2-1)
  let α:=r*a
  let β:= -(r^2)*a*x/2
  let δ:=2*h^2*r^2
  have asp:τ*r*|a|≤1:=by rw [abs_of_nonneg an,←size];nlinarith only [mul_le_mul_of_nonneg_left ah (mul_nonneg tp.le rp.le)]
  have xsp:τ*r*|x|≤1:=by rw [abs_of_nonneg xn,←size];nlinarith only [mul_le_mul_of_nonneg_left xh (mul_nonneg tp.le rp.le)]
  have ab:|α| *τ≤1:=by dsimp [α];rw [abs_mul,abs_of_pos rp];convert asp using 1;ring
  have bb:|β| *τ^2≤1:=by
    have h':=mul_le_mul asp xsp (by positivity : 0≤τ*r*|x|) zero_le_one
    rw [abs_of_nonneg an,abs_of_nonneg xn] at h'
    dsimp [β];rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg r),abs_of_nonneg an,abs_of_nonneg xn,abs_of_pos (by norm_num :(0:ℝ)<2)]
    nlinarith only [h']
  have db:|δ| *τ^2≤2:=by dsimp [δ];rw [abs_of_nonneg (by positivity : 0≤2*h^2*r^2)];have eq:=congrArg (fun z:ℝ=>z^2) size;dsimp only at eq;nlinarith only [eq]
  have cut(y:Vec p):|u y|≤τ:=by dsimp [u,truncate];split_ifs with hold;exact hold;simpa only [abs_zero] using tp.le
  have um:Measurable u:=by unfold u truncate;exact (measurable_pi_apply j).ite (measurableSet_le (measurable_pi_apply _).abs measurable_const) measurable_const
  have fm:Measurable f:=by dsimp [f];fun_prop
  have gm:Measurable g:=by dsimp [g];fun_prop
  have ep(y:Vec p):|u y^2-1|≤τ^2:=by have z:=pow_le_pow_left₀ (abs_nonneg _) (cut y) 2;rw [sq_abs] at z;exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (u y),sq_nonneg (τ-1),ht],by linarith⟩
  have gb(y):|g y|≤r^2*τ^2:=by dsimp [g];rw [abs_mul,abs_of_nonneg (sq_nonneg r)];gcongr;exact ep y
  have off(y):a*f y=α*u y+β*(u y^2-1):=by dsimp [f,α,β];ring
  have fb(y):|a*f y|≤2:=by
    rw [off];apply (abs_add_le ..).trans;rw [abs_mul α (u y),abs_mul β (u y^2-1)]
    linarith only [mul_le_mul_of_nonneg_left (cut y) (abs_nonneg α),mul_le_mul_of_nonneg_left (ep y) (abs_nonneg β),ab,bb]
  have f0:cutPhase {j} τ (fun _=>r) (fun _=> -(r^2)*x/2)=f:=by funext y;simp [cutPhase,f,u];ring
  have θ0:cutPhase {j} τ (fun _=>r*a) (fun _=> -(r^2)*a*x/2)=(fun y=>a*f y):=by funext y;rw [off];simp [cutPhase,α,β,u]
  let Z:=src P j τ α β
  have mz:(∫y:Vec p,exp (a*f y) ∂(P:Measure _))=Z:=by unfold Z src;simp_rw [off];rfl
  have shifted (d:ℝ):(∫y:Vec p,exp (a*f y+d*g y) ∂(P:Measure _))=src P j τ α (β+d*r^2):=by
    unfold src;apply integral_congr_ae;apply ae_of_all;intro y;change exp (a*f y+d*g y)=exp (α*u y+(β+d*r^2)*(u y^2-1));rw [off];apply congrArg exp;dsimp [g,u];ring
  have ax:a*x≤h^2:=by rw [pow_two];exact mul_le_mul ah xh xn hp.le
  have normR:m*r^2=1:=by simpa [m] using norm
  have ee:m*(α^2/2)=a^2/2:=by dsimp [α];rw [mul_pow];nlinarith only [congrArg (fun z:ℝ=>z*(a^2/2)) normR]
  let v:=(1-ρ^2)/8
  have vp:0≤v:=by dsimp [v];nlinarith [mul_pos (sub_pos.mpr r1) (show 0<1+ρ by linarith)]
  have part(k' l':ℕ)(equal:k'+l'=k+l)(lp':0<l')(bkl:k+l≤3*l'):
      ((array (P:Measure (Vec p)) k').prod (array (P:Measure _) l')).real (stripEvent f g x)≤
      exp (a^2/2-a*x)*C*(2*x*(4*E/(h^2)^2)+exp (-(m*v/3))*(2*(3+2*exp 1))):=by
    have mEq:((k'+l':ℕ):ℝ)=m:=by rw [equal,Nat.cast_add]
    have s:=hs P j k' l' α β δ mom std ab bb db
    dsimp only at s
    rw [mEq] at s
    obtain ⟨second,plus,minus⟩:=s es ws
    have win:=hw (m:=k+l) (l:=l') P j r a x lp' bkl norm rp asp xsp mom gap
    dsimp only at win
    rw [f0,θ0] at win
    have R:=iid_strip (P:Measure _) f g fm gm k' l' an xn (sq_pos_of_pos hp) Cp.le (exp_pos _).le ax (by norm_num) fb
      (by positivity : 0≤r^2*τ^2) gb (c:=α^2/2) (E:=E) (M:=3+2*exp 1) win
    dsimp only at R
    rw [mz] at R
    simp_rw [shifted] at R
    rw [show 2*h^2*r^2=δ by rfl,show -(2*h^2)*r^2= -δ by dsimp [δ];ring,zero_mul,add_zero] at R
    simp only [add_zero] at second
    rw [mEq,ee] at R
    have res:=R plus minus second
    have eps:exp (-((l':ℝ)*v))≤exp (-(m*v/3)):=by
      apply exp_le_exp.mpr
      have half:m≤3*(l':ℝ):=by dsimp [m];exact_mod_cast bkl
      apply neg_le_neg;apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr;exact (mul_le_mul_of_nonneg_right half vp).trans_eq (by ring)
    change _ ≤ exp (a^2/2-a*x)*C*(2*x*(4*E/(h^2)^2)+exp (-((l':ℝ)*v))*(2*(3+2*exp 1))) at res
    exact res.trans (by gcongr)
  have S:=tangent_split (P:Measure _) u um weak k l xn rp norm
  exact S.trans ((add_le_add (part k l rfl lp bl) (part l k (Nat.add_comm ..) kp bk)).trans_eq (by dsimp only [v];ring))
end SelfNormalized.AdaptiveMarks
end
