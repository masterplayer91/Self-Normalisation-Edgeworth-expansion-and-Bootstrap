import SelfNormalized.Section829DesignPlus
import SelfNormalized.Section828Difference
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}

variable [NeZero p]
/-- Uniform finite-difference expansion at the original, random cutoff.
The compensated term still contains the observed decision. -/
theorem pointwise_plus (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η<1/2):
    ∃(N D H T B A F L R:ℝ)(χ:ScatterSpace p→ℝ),0<N ∧ 0<D ∧ 0≤H ∧ 0<T ∧ 0<B ∧
      0<A ∧ 0<F ∧ 0≤L ∧ 0<R ∧ 4*D≤1/2 ∧ 36*(p:ℝ)*(4*D)≤κ/2 ∧
      ChartReady (η/2) D H (correl P) χ ∧ CutLip χ ∧
    ∀n:ℕ,∀[NeZero n],N<(n:ℝ)^2 → 1/(n:ℝ)≤η/2 →
    ∃(w:NumSpace p→ℂ)(Mol:NumSpace p→ℝ)(d₀:Rows n p)(S:Set (Rows n p)),
      KernelLaw n T w Mol ∧ (∀s,w (-s)=w s) ∧ d₀∉badScatter P n D ∧
      (∀v,2*D<‖v‖→χ v=0) ∧ (sample P n).real (badScatter P n D)≤L/(n:ℝ)^2 ∧
      (∀t∈Icc (η/2) (1-η/2),SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ t))) ∧
      CloseModel P n η A F L (globalMark w χ d₀) S ∧
      ∀a∈Icc η (1-η), (∀x, |globalMark w χ d₀ a x|≤B) ∧
        Integrable (compensated w χ d₀ a) (sample P n) ∧
        |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-a-
          (∫x,compensated w χ d₀ a x ∂sample P n)|≤R/(n:ℝ)^2:=by
  have eh:=half_pos ep
  obtain ⟨L,N,c,K,H,B,V,C,T,Z,D,χ,lp,np,cp,ks,hn,bn,vp,cc,tp,zp,dp,ds,sm,ready,lχ,good⟩:=
    joined_design_plus P std hm sp kp up gap bp ru eh (by linarith)
  obtain ⟨J,jp,gb⟩:=uniform_global P (pop_correlation P std hm sp) kp dp ds sm hn eh zp
  obtain ⟨W,wp,gr⟩:=uniform_ref P (pop_correlation P std hm sp) kp dp ds sm hn eh zp
  obtain ⟨R,rp,face⟩:=uniform_face P std hm gap bp ru eh dp hn zp tp ready
  obtain ⟨E,ee,bad⟩:=scatter_close P hm (show 0<D/3 by positivity)
  let G:=T+16*p+E
  have gp:0<G:=by unfold G;positivity
  obtain ⟨_,_,ap,fp⟩:=close_pos p ep cp ks.le vp.le cc.le zp tp.le
  have ln:0≤closeL p M η c K V C Z T L E:=by unfold closeL;positivity
  have dn:doubleRate b ρ≤damping b ρ:=(half_le_self (mixRate_pos bp ru).le).trans (mixRate_le bp ru)
  let L₀:=closeL p M η c K V C Z T L E
  let A₀:=closeA p c K V C Z T
  let F₀:=closeF p c K V C Z T
  let J₀:=slopeCost P (doubleRate b ρ) Z (avgCost p M A₀ F₀ J L₀) J W E (T+16*p)
  refine ⟨N,D,H,T,J,A₀,F₀,L₀,R+(N+G)+|J₀|,χ,np,dp,hn,tp,jp,ap,fp,ln,by positivity,ds,sm,ready,lχ,?_⟩
  intro n inst large sh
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
  have el:E≤L₀:=by unfold L₀ closeL;linarith [abs_nonneg ((1+p*M)/closeRadius p η c K V C Z T)]
  refine ⟨w,Mol,d₀,S,q,sym,hd,cut,bs.trans (div_le_div_of_nonneg_right el (sq_nonneg _)),smooth,cs,?_⟩
  intro a ha
  have h:=sub a ha
  have sp:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hs:a+1/(n:ℝ)∈Icc (η/2) (1-η/2):=by
    constructor <;> linarith [h.1,ha.2,show 0<1/(n:ℝ) by positivity]
  have mm:=m.meas a h
  have mb:=m.bd a h
  have cl:CloseModel P n η A₀ F₀ L₀ (globalMark w χ d₀) S:=cs
  obtain ⟨i,v⟩:=mean_abs_mark hm cl ap.le fp.le ln jp.le ha mm mb
  have e:=scaled_slope std hm gap bp ru eh zp.le sym lip h hs h jp.le wp.le
    (by positivity : 0≤T+16*p) i mb v bs (fun x hx=>gerr x hx _ hs) (fun x hx=>gerr x hx _ h)
    (fun x=>gr n d₀ x w χ hd cut lipK smooth _ hs _ h) (hg _ hs).2.1 (hg _ h).2.1
  have gain:=correction_center hn (smooth a h) (plain a h).1 (plain a h).2 (bias a h)
  have k:=(f a h (smooth a h)).2
  refine ⟨mb,?_⟩
  exact residual_transfer P (ep.trans_le ha.1) (by linarith [ha.2]) k.1 k.2 i gain
    ⟨e.1,e.2.trans (div_le_div_of_nonneg_right (le_abs_self J₀) (sq_nonneg _))⟩

#print axioms pointwise_plus

end SelfNormalized.TwoRunBounds.Pop
end
