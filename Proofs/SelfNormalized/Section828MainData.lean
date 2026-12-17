import SelfNormalized.Section828Rank
import SelfNormalized.Section828CloseResult
import SelfNormalized.Section828GaussReady
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}

variable [NeZero p] [NeZero n] {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p} {D N J K F C A :ℝ} {Mol:NumSpace p→ℝ}

theorem correction_center (hn:0≤H)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ t)))
    (gi:Integrable (gaussValue w χ d₀ t) (sample P n))
    (plain:(∫x,|gaussValue w χ d₀ t x-t| ∂sample P n)≤T/(n:ℝ)^2)
    (bias:Integrable (commonBias w χ d₀ t) (sample P n) ∧
      |cdf P n t-t-(∫x,commonBias w χ d₀ t x ∂sample P n)|≤N/(n:ℝ)^2):
    |cdf P n t-t-(∫x,globalMark w χ d₀ t x ∂sample P n)|≤(N+T)/(n:ℝ)^2:=by
  have e:(fun x=>globalMark w χ d₀ t x) =
      fun x=>commonBias w χ d₀ t x-(gaussValue w χ d₀ t x-t):=by
    funext x;rw [globalMark,anchored_mark hn hf];ring
  have i:Integrable (fun x=>gaussValue w χ d₀ t x-t) (sample P n):=gi.sub (integrable_const _)
  rw [e,integral_sub bias.1 i,show ∀ x y z:ℝ,x-(y-z)=x-y+z by intros;ring,add_div]
  exact (abs_add_le ..).trans (add_le_add bias.2 (abs_integral_le_integral_abs.trans plain))

theorem RankModel.narrow {h:ℝ→Rows n p→ℝ} (rm:RankModel P n (η/2) B C h) (ep:0<η):
    RankModel P n η B C h:=by
  have sub(t)(ht:t∈Icc η (1-η)):t∈Icc (η/2) (1-η/2):=⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ⟨fun t ht=>rm.meas t (sub t ht),fun t ht=>rm.bd t (sub t ht),
    fun t ht s hs=>rm.lip t (sub t ht) s (sub s hs),
    fun t ht v hv=>rm.shift t (sub t ht) v (sub v hv),
    fun t ht s hs v hv=>rm.change t (sub t ht) s (sub s hs) v (sub v hv)⟩

theorem rankPrice_nn (P:RowLaw p) (d V:ℝ) (bn:0≤B) (ln:0≤L) (tn:0≤T):
    0≤rankPrice P d B V L T:=by
  unfold rankPrice jointBill
  positivity

/-- The cutoff, the population bias and both signed rank estimates use a
single fitted correction. The exceptional set has no dependence on level. -/
theorem simultaneous_rank (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η<1/2):
    ∃N A B C F L J:ℝ,0<N ∧ 0≤A ∧ 0≤B ∧ 0≤C ∧ 0≤F ∧ 0≤L ∧ 0≤J ∧
    ∀n:ℕ,∀[NeZero n],N<(n:ℝ)^2 →
    ∃(h:ℝ→Rows n p→ℝ)(S:Set (Rows n p)),RankModel P n η B C h ∧
      CloseModel P n η A F L h S ∧
      ∀t∈Icc η (1-η),|cdf P n t-t-(∫x,h t x ∂sample P n)|≤J/(n:ℝ)^2:=by
  have eh:=half_pos ep
  obtain ⟨L,N,c,K,H,B,V,C,T,Z,D,χ,lp,np,cp,ks,hn,bn,vp,cc,tp,zp,dp,ds,sm,ready,good⟩:=
    joined_design P std hm sp kp up gap bp ru eh (by linarith)
  obtain ⟨J,jp,gb⟩:=uniform_global P (pop_correlation P std hm sp) kp dp ds sm hn eh zp
  obtain ⟨R,rp,face⟩:=uniform_face P std hm gap bp ru eh dp hn zp tp ready
  obtain ⟨E,ee,bad⟩:=scatter_close P hm (show 0<D/3 by positivity)
  let G:=T+16*p+E
  have gp:0<G:=by unfold G;positivity
  obtain ⟨_,_,ap,fp⟩:=close_pos p ep cp ks.le vp.le cc.le zp tp.le
  have ln:0≤closeL p M η c K V C Z T L E:=by unfold closeL;positivity
  have dn:doubleRate b ρ≤damping b ρ:=(half_le_self (mixRate_pos bp ru).le).trans (mixRate_le bp ru)
  refine ⟨N,_,J,_,_,_,N+G,np,ap.le,jp.le,rankPrice_nn P (doubleRate b ρ) Z jp.le rp.le gp.le,
    fp.le,ln,by positivity,?_⟩
  intro n inst large
  obtain ⟨w,Mol,d₀,q,sym,le,bias,hd,cut,lipK,lip,smooth,bd⟩:=good n large
  have bs:(sample P n).real (badScatter P n D)≤E/(n:ℝ)^2:=bad n (NeZero.pos _)
  obtain ⟨gerr,hg⟩:=gauss_ready std eh dp ds ready q tp.le hn le hd smooth
  have plain(t)(ht:t∈Icc (η/2) (1-η/2)):
      Integrable (gaussValue w χ d₀ t) (sample P n) ∧
      (∫x,|gaussValue w χ d₀ t x-t| ∂sample P n)≤G/(n:ℝ)^2:=by
    obtain ⟨_,i,u⟩:=hg t ht
    exact ⟨i,gauss_replace (show t∈Icc (0:ℝ) 1 from ⟨eh.le.trans ht.1,by linarith [ht.2]⟩)
      (by positivity : 0≤T+16*p) i u bs (fun x hx=>gerr x hx t ht)⟩
  have f:=face n w Mol d₀ q hd le (lift_lip (doubleRate_pos bp ru) dn lip)
  have m:=rank_model std hm gap bp ru eh jp.le zp.le hn sym smooth lip
    (fun x=>gb n d₀ x w χ hd cut lipK smooth) (fun t ht=>(f t ht (smooth t ht)).2) plain
  have sub(t)(ht:t∈Icc η (1-η)):t∈Icc (η/2) (1-η/2):=⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨S,cs⟩:=close_model ep eu cp ks.le hn vp.le cc.le zp tp.le hm q sym le hn
    (fun t ht=>smooth t (sub t ht)) (fun x hx t ht=>gerr x hx t (sub t ht)) bd bs
  refine ⟨globalMark w χ d₀,S,m.narrow ep,cs,?_⟩
  intro t ht
  have h:=sub t ht
  exact correction_center hn (smooth t h) (plain t h).1 (plain t h).2 (bias t h)

#print axioms simultaneous_rank

end SelfNormalized.TwoRunBounds.Pop
end
