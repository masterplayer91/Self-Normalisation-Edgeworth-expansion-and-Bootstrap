import BetaError
import FractionalLower
namespace SelfNormalized.SharpClass
open Filter Set Real Specification PositiveScalar Experiments DeletedGaussianTail BetaError
open scoped Topology
noncomputable section
def admissible {p:ℕ}(P:RowLaw p)(q M ρ:ℝ):Prop:=standardRows P ∧ spectralBounds P 1 1 ∧ momentBound P q M ∧ projectedGap P p 1 ρ
theorem weaken {p:ℕ}{P:RowLaw p}{q M M' r r':ℝ}(m:M≤M')(u:r≤r')
 (std:standardRows P)(sp:spectralBounds P 1 1)(mom:momentBound P q M)(gap:projectedGap P p 1 r):
 admissible P q M' r':=⟨std,sp,fun j=>⟨(mom j).1,(mom j).2.trans m⟩,
 fun J a b v w c=>(gap J a b v w c).trans u⟩
theorem lower (s:ℕ)(hs:2≤s){δ:ℝ}(dp:0<δ)(du:δ≤1):
 let q:ℝ:=(s:ℝ)+1+δ
 ∃ c M ρ:ℝ,0<c ∧ 0<M ∧ 0≤ρ ∧ ρ<1 ∧ ∀p:ℕ→ℕ,Tendsto p atTop atTop →
 Tendsto (fun n:ℕ=>(ell (p n))^3/((n+1:ℕ):ℝ)) atTop (𝓝 0) →
 ∀ᶠ n in atTop,∃(P:RowLaw (p n))(B:Set (Vec (p n))),admissible P q M ρ ∧ isRectangle B ∧
 c*((wScale (n+1) (p n))^s+tailScale (n+1) (p n) q)≤
 |rectangleMass P (n+1) B-expansion P gaussianIdentity B s (n+1)|:=by
 intro q
 obtain ⟨a,M,ap,F⟩:=FractionalLower.lower s hs dp du
 obtain ⟨L,hL,D,dn,T⟩:=asymptotic s hs
 obtain ⟨g,gp,G⟩:=BetaRemainder.gap
 let ρ:=max (exp (-g)) (exp (-(1/48:ℝ)))
 let Mom:=max ((3:ℝ)^q) M
 let c:=min (|D|/2) a /2
 have d:=abs_pos.mpr dn
 have cp:0<c:=by dsimp [c];positivity
 refine ⟨c,Mom,ρ,cp,lt_of_lt_of_le (by positivity:0<(3:ℝ)^q) (le_max_left _ _),
  (exp_pos _).le.trans (le_max_left _ _),max_lt (exp_lt_one_iff.mpr (by linarith)) (exp_lt_one_iff.mpr (by norm_num)),?_⟩
 intro p hp dim
 let x:=fun n=>BetaThreshold.ustar L (p n)
 let y:=fun n=>BetaThreshold.ustar 1 (p n)
 have qx:∀ᶠ n in atTop,(p n:ℝ)*Q (x n)=L:=hp.eventually (BetaThreshold.ustar_eq L hL.1)
 have qy:∀ᶠ n in atTop,(p n:ℝ)*Q (y n)=1:=hp.eventually (BetaThreshold.ustar_eq 1 (by norm_num))
 have S:=subcritical T hs (fun n=>n+1) p x (tendsto_atTop_mono (fun n=>Nat.le_succ n) tendsto_id) hp (tendsto_const_nhds.congr' (qx.mono fun _ h=>h.symm)) dim
 have lb:=S.abs.eventually_const_lt (show |D|/2 < |D| by linarith)
 filter_upwards [lb,F p y hp qy dim,hp.eventually_gt_atTop 0] with n A U pn
 let v:=(wScale (n+1) (p n))^s
 let b:=tailScale (n+1) (p n) q
 have vp:0<v:=pow_pos (BetaError.wp (Nat.succ_pos _) pn) _
 have cm:2*c ≤ |D|/2:=by dsimp [c];linarith only [min_le_left (|D|/2) a]
 have ca:2*c≤a:=by dsimp [c];linarith only [min_le_right (|D|/2) a]
 by_cases big:b≤v
 · refine ⟨BetaPopulation.row (p n),BetaProductJet.box (p n) (x n),?_,BetaProductJet.box_rect _ _,?_⟩
   · obtain ⟨std,sp,_⟩:=BetaPopulation.geometry (p n)
     exact weaken (le_max_left _ _) (le_max_left _ _) std sp (BetaPopulation.moment _ (by dsimp [q];positivity)) (G _ _)
   · change |D|/2 < |err s (n+1) (p n) (x n)/v| at A
     rw [abs_div,abs_of_pos vp,lt_div_iff₀ vp] at A
     change c*(v+b)≤_
     exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left big cp.le,mul_le_mul_of_nonneg_right cm vp.le] : c*(v+b) ≤ |D|/2*v) A.le
 · obtain ⟨P,V,_,cls,J⟩:=U
   let B:=BetaProductJet.box (p n) (y n)
   let e:=fun (P:RowLaw (p n))=>|rectangleMass P (n+1) B-expansion P gaussianIdentity B s (n+1)|
   have get (R:RowLaw (p n)) (r:R∈({P,V}:Set (RowLaw (p n)))):admissible R q Mom ρ:=by
     obtain ⟨_,st,sp,mo,ga⟩:=cls R r
     exact weaken (le_max_right _ _) (le_max_right _ _) st sp mo ga
   have bb:v≤b:=le_of_not_ge big
   have bpos:=vp.le.trans bb
   have bound:c*(v+b)≤max (e P) (e V):=le_trans (by nlinarith only [mul_le_mul_of_nonneg_left bb cp.le,mul_le_mul_of_nonneg_right ca bpos] : c*(v+b)≤a*b) J
   by_cases o:e P≤e V
   · exact ⟨V,B,get V (by simp),BetaProductJet.box_rect _ _,bound.trans_eq (max_eq_right o)⟩
   · exact ⟨P,B,get P (by simp),BetaProductJet.box_rect _ _,bound.trans_eq (max_eq_left (le_of_not_ge o))⟩
end
end SelfNormalized.SharpClass
#print axioms SelfNormalized.SharpClass.lower
