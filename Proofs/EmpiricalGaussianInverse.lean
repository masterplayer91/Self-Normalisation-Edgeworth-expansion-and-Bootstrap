import EmpiricalGaussianLocalization
import EmpiricalGaussianVariation
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace SelfNormalized.EmpiricalGaussian
open Experiments Specification OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil)

def critical {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(s:Bool)(a:ℝ):ℝ:=Rank.lowerQuantile (diagonalCdf A s) a

theorem exact_inverse {F:ℝ→ℝ}(mono:Monotone F)(cont:Continuous F){L U c a:ℝ}(ord:L≤U)
    (cp:0<c)(alo:F L<a)(ahi:a<F U)(slope:∀s∈Icc L U,∀t∈Icc L U,s≤t → c*(t-s)≤F t-F s):
    let z:=Rank.lowerQuantile F a
    z∈Icc L U ∧ F z=a:=by
  obtain ⟨t,bt,te⟩:a∈F '' Icc L U:=intermediate_value_Icc ord cont.continuousOn ⟨alo.le,ahi.le⟩
  have low:∀w∈{u|a≤F u},t≤w:=by
    intro w hw
    by_contra! wt
    have Lw:L≤w:=by by_contra! h;exact (not_le.mpr alo) ((show a≤F w from hw).trans (mono h.le))
    have sc:=slope w ⟨Lw,wt.le.trans bt.2⟩ t bt wt.le
    have pos:=mul_pos cp (sub_pos.mpr wt)
    have hw':a≤F w:=hw
    linarith only [sc,pos,te,hw']
  have tt:t∈{u|a≤F u}:=te.ge
  have e:Rank.lowerQuantile F a=t:=le_antisymm (csInf_le ⟨_,low⟩ tt) (le_csInf ⟨t,tt⟩ low)
  simpa only [e] using And.intro bt te

/-- The actual Gaussian one- or two-sided maximum has a uniformly Lipschitz central quantile
as its precision varies over a spectral class, even when both levels vary. -/
theorem central_quantile (p:ℕ) (s:Bool){η l u:ℝ}(ηp:0<η)(ηu:η≤1/2)(lp:0<l)(up:0<u):
    ∃C:ℝ,0<C ∧ ∀(A H D J:Matrix (Fin (p+1)) (Fin (p+1)) ℝ),
    (∀i,(A*A.transpose) i i=1) → (∀i,(D*D.transpose) i i=1) →
    H*(A*A.transpose)=1 → J*(D*D.transpose)=1 →
    (∀x,l*qsize x≤bil H x x) → (∀x,bil H x x≤u*qsize x) →
    (∀x,l*qsize x≤bil J x x) → (∀x,bil J x x≤u*qsize x) →
    ∀ε:ℝ,0≤ε → (∀x,|bil H x x-bil J x x|≤ε*qsize x) →
    ∀a∈Icc η (1-η),∀b∈Icc η (1-η),
    diagonalCdf A s (critical A s a)=a ∧ |critical A s a-critical D s b|≤C*(|a-b|+ε):=by
  obtain ⟨L,U,LU,Lpos,ends⟩:=central_band p ηp ηu s
  let v:=if s then 0 else L-2
  let w:=if s then L/2 else L-1
  let B:=|L|+|U|+2
  have Bp:0≤B:=by dsimp [B];positivity
  have LB:-B≤L:=by dsimp [B];linarith [neg_abs_le L,abs_nonneg U]
  have UB:U≤B:=by dsimp [B];linarith [le_abs_self U,abs_nonneg L]
  have vb:-B≤v:=by dsimp [v,B];split <;> linarith [neg_abs_le L,abs_nonneg U,abs_nonneg L]
  have wb:w≤B:=by dsimp [w,B];split <;> linarith [le_abs_self L,abs_nonneg U,abs_nonneg L]
  have vw:v<w:=by cases s <;> simp [v,w] <;> first | linarith | exact Lpos rfl
  have edge:∀z∈Ioc v w,(if s then |z| else z)≤L:=by
    intro z hz
    cases s
    · have H:=hz.2;dsimp [w] at H;change z≤L;linarith
    · have h0:=hz.1;have h1:=hz.2;dsimp [v] at h0;dsimp [w] at h1
      change |z|≤L;rw [abs_of_nonneg h0.le];linarith [Lpos rfl]
  let c:=floorDensity (p+1) l u B*(w-v)^p
  have cp:0<c:=mul_pos (floorDensity_pos _ lp) (pow_pos (sub_pos.mpr vw) _)
  let V:=4*mass (p+1) (l/2)/(l*mass (p+1) u)
  have Vp:0<V:=by dsimp [V]; exact div_pos (mul_pos (by norm_num) (mass_pos _ (half_pos lp))) (mul_pos lp (mass_pos _ up))
  refine ⟨(1+V)/c,by positivity,?_⟩
  intro A H D J dA dD iv jv lo hi lo' hi' ε ep dif a ba b bb
  have sA:=slope_on_band p A H iv lp up.le Bp lo hi s vw LB UB vb wb edge (fun hs=>(Lpos hs).le)
  have sD:=slope_on_band p D J jv lp up.le Bp lo' hi' s vw LB UB vb wb edge (fun hs=>(Lpos hs).le)
  have eA:=ends A dA
  have eD:=ends D dD
  obtain ⟨zA,exactA⟩:=exact_inverse (cdf_mono A s) (cdf_cont A dA s) LU.le cp (eA.1.trans_le ba.1) (a:=a) (ba.2.trans_lt eA.2) sA
  obtain ⟨zD,exactD⟩:=exact_inverse (cdf_mono D s) (cdf_cont D dD s) LU.le cp (eD.1.trans_le bb.1) (bb.2.trans_lt eD.2) sD
  refine ⟨exactA,?_⟩
  let x:=critical A s a;let y:=critical D s b
  have tv:=gaussian_event_variation A D H J iv jv lp up ep lo lo' hi dif (testSet s y) (test_meas _ s y)
  change |diagonalCdf A s y-diagonalCdf D s y|≤V*ε at tv
  have e1:diagonalCdf D s y=b:=exactD
  have e2:diagonalCdf A s x=a:=exactA
  rw [e1] at tv
  have reverse:c*|x-y|≤|diagonalCdf A s x-diagonalCdf A s y|:=by
    rcases le_total x y with xy|yx
    · rw [abs_of_nonpos (sub_nonpos.mpr xy),abs_of_nonpos (sub_nonpos.mpr (cdf_mono A s xy)),neg_sub,neg_sub]
      exact sA x zA y zD xy
    · rw [abs_of_nonneg (sub_nonneg.mpr yx),abs_of_nonneg (sub_nonneg.mpr (cdf_mono A s yx))]
      exact sA y zD x zA yx
  rw [e2] at reverse
  have triangle:=abs_sub_le a b (diagonalCdf A s y)
  rw [abs_sub_comm b] at triangle
  have total:=reverse.trans (triangle.trans (add_le_add_left tv _))
  change |x-y| ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ cp]
  nlinarith only [total,mul_nonneg Vp.le (abs_nonneg (a-b)),ep]
end SelfNormalized.EmpiricalGaussian
