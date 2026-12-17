import CriticalDimensions
import BetaError
namespace SelfNormalized.BetaCritical
open Filter Real Set Specification BetaError DeletedGaussianTail
open CriticalDimensions
open scoped Topology
noncomputable section
theorem actual {s:ℕ}(hs:2≤s){L D:ℝ}(lp:0<L)(dn:D≠0)
 (T:∀(p:ℕ→ℕ)(x:ℕ→ℝ),Tendsto p atTop atTop→Tendsto (fun n=>(p n:ℝ)*Q (x n)) atTop (𝓝 L)→
 Tendsto (fun n=>term s (p n) (x n)) atTop (𝓝 D)):
 ∃ (N p:ℕ→ℕ)(x:ℕ→ℝ)(c z:ℝ),StrictMono N ∧ Tendsto p atTop atTop ∧ 0<c ∧ 0<z ∧
 (∀ᶠ n in atTop,(p n:ℝ)*Q (x n)=L) ∧
 Tendsto (fun n=>log (p n:ℝ)/(N n:ℝ)^(1/3:ℝ)) atTop (𝓝 c) ∧
 Tendsto (fun n=>|err s (N n) (p n) (x n)|) atTop (𝓝 z):=by
 obtain ⟨C,cp,H⟩:=diff s hs
 have dp:=abs_pos.mpr dn
 have tiny:=(small.const_mul C).eventually_lt_const (show C*0 < |D|/4 by linarith)
 obtain ⟨k,hk,kw⟩:=( (eventually_gt_atTop 0).and tiny).exists
 let x:=fun t=>BetaThreshold.ustar L (p t)
 have q:∀ᶠ t in atTop,(p t:ℝ)*Q (x t)=L:=p_inf.eventually (BetaThreshold.ustar_eq L lp)
 have tlim:=T p x p_inf (tendsto_const_nhds.congr' (q.mono fun _ h=>h.symm))
 have norm:=tlim.abs
 have lim:=scale hk
 let W:=w k
 let F:=fun t=>|err s (N k t) (p t) (x t)|
 have a:0<W:=CriticalDimensions.wp hk
 have b:0<(|D|/4)*(W/2)^s:=by positivity
 have band:∀ᶠ t in atTop,F t∈Icc ((|D|/4)*(W/2)^s) ((3*|D|)*(2*W)^s):=by
   have cb: C*W < |D|/2:=by change C*W < |D|/4 at kw;linarith
   filter_upwards [norm.eventually_const_lt (show 3*|D|/4 < |D| by linarith),
     norm.eventually_lt_const (show |D|<2*|D| by linarith),
     (lim.const_mul C).eventually_lt_const cb,
     lim.eventually_const_lt (show W/2<W by linarith),lim.eventually_lt_const (show W<2*W by linarith),
     (n_mono hk).tendsto_atTop.eventually_gt_atTop 0,p_inf.eventually_gt_atTop 0] with t lo hi cw wl wu np pp
   let v:=wScale (N k t) (p t)
   let E:=err s (N k t) (p t) (x t)/v^s
   let A:=term s (p t) (x t)
   have h:|E-A|≤C*v:=H _ _ np pp _
   have h1:=abs_sub_abs_le_abs_sub E A
   have h2:=abs_sub_abs_le_abs_sub A E
   rw [abs_sub_comm A E] at h2
   change _ < |A| at lo
   change |A|<_ at hi
   change C*v<_ at cw
   have low:|D|/4 ≤ |E|:=by linarith
   have high:|E|≤3*|D|:=by linarith
   have vp:0<v:=BetaError.wp np pp
   have id:F t=|E| *v^s:=by dsimp [F,E];rw [abs_div,abs_of_pos (pow_pos vp _),div_mul_cancel₀ _ (pow_ne_zero s vp.ne')]
   rw [id]
   exact ⟨mul_le_mul low (pow_le_pow_left₀ (by positivity) wl.le _) (by positivity) (abs_nonneg _),
     mul_le_mul high (pow_le_pow_left₀ vp.le wu.le _) (pow_nonneg vp.le _) (by positivity)⟩
 obtain ⟨z,hz,f,hf,hlim⟩:=isCompact_Icc.tendsto_subseq' band.frequently
 exact ⟨N k ∘ f,p ∘ f,x ∘ f,c k,z,(n_mono hk).comp hf,p_inf.comp hf.tendsto_atTop,CriticalDimensions.cp hk,
   lt_of_lt_of_le b hz.1,hf.tendsto_atTop.eventually q,(ratio hk).comp hf.tendsto_atTop,hlim⟩
end
end SelfNormalized.BetaCritical
#print axioms SelfNormalized.BetaCritical.actual
