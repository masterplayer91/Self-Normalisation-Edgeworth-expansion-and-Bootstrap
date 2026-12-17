import MarkWindow
namespace SelfNormalized.FractionalLower
open MeasureTheory Filter Real Set MomentJets FractionalClass SharpArbitraryMarks SharpSeparation
open MomentSeparation MarkWindow Specification Experiments PositiveScalar DeletedGaussianTail
open scoped Topology
noncomputable section
local instance (s:ℕ):MeasurableSpace (Option (Fin s)):=⊤
local instance (s:ℕ):DiscreteMeasurableSpace (Option (Fin s)):=⟨fun _=>trivial⟩

/-- Proposition 2.8(ii), total sample size m+1 and arbitrary subcritical
dimension sequence. The same class constants work for all such sequences. -/
theorem lower (s:ℕ) (ss:2≤s) {δ:ℝ} (dp:0<δ) (_du:δ≤1):
 let q:ℝ:=(s:ℝ)+1+δ
 ∃ c M:ℝ,0<c ∧ ∀(p:ℕ→ℕ)(x:ℕ→ℝ),Tendsto p atTop atTop →
 (∀ᶠ m in atTop,(p m:ℝ)*Q (x m)=1) →
 Tendsto (fun m:ℕ=>(ell (p m))^3/((m+1:ℕ):ℝ)) atTop (𝓝 0) →
 ∀ᶠ m in atTop, ∃ P V:RowLaw (p m),
 agreement (s+1) P V ∧
 (∀ R∈({P,V}:Set (RowLaw (p m))),hasSmoothSymmetricMarginals R ∧ standardRows R ∧
 spectralBounds R 1 1 ∧ momentBound R q M ∧ projectedGap R (p m) 1 (exp (-(1/48:ℝ)))) ∧
 let B:=univ.pi (fun _:Fin (p m)=>Iic (x m))
 c*tailScale (m+1) (p m) q≤max |rectangleMass P (m+1) B-expansion P gaussianIdentity B s (m+1)|
  |rectangleMass V (m+1) B-expansion V gaussianIdentity B s (m+1)| := by
 intro q
 have q3:3<q:=by
   dsimp [q]
   have : (2:ℝ)≤s:=by exact_mod_cast ss
   linarith
 obtain ⟨a,W,V,M,neq,adm⟩:=GrowingMarkLaws.admissible_pair s ss (lt_trans (by norm_num) q3)
 let d:=|MomentSeparation.average W (growingResponse ∘ a)-MomentSeparation.average V (growingResponse ∘ a)|
 have dp':0<d:=abs_pos.mpr (sub_ne_zero.mpr neq)
 let L:ℝ:=(2:ℝ)^(q/2)/2
 let c:=exp (-4)/4*(L*d)
 have lp:0<L:=by dsimp [L];positivity
 have cp:0<c:=by dsimp [c];positivity
 refine ⟨c,M,cp,?_⟩
 intro p x hp quant dim
 obtain ⟨hx,big,hz,ratio⟩:=SubcriticalDimension.rates p x q3 hp quant dim
 have hw:=FullSingleLimit.limit W a id x tendsto_id hx big
 have hv:=FullSingleLimit.limit V a id x tendsto_id hx big
 have ret:=EventualMarkBounds.retention (r q x) (non q x) hz
 have D:=((ret.mul (hw.sub hv).abs).sub (hz.const_mul MarkWindow.K))
 simp only [one_mul,mul_zero,sub_zero] at D
 have lowerlim:=(ratio.mul D).const_mul (exp (-4)/2)
 have lt:c<exp (-4)/2*(L*d):=by dsimp [c];linarith only [cp,show 2*c=exp (-4)/2*(L*d) by dsimp [c];ring]
 have H:=lowerlim.eventually_const_lt lt
 let J:=MomentSeparation.average W (fun j=>(a j)^2)
 have rad:= (hz.mul_const |J|).eventually_lt_const (show (0:ℝ)*|J|<1 by simp)
 filter_upwards [H,MarkWindow.upper W a p x q hx big hz quant,MarkWindow.upper V a p x q hx big hz quant,
   hp.eventually_ge_atTop 4, quant,hx.eventually_ge_atTop 1,eventually_gt_atTop 0,EventualMarkBounds.size x hx big,
   rare q x hz,rad] with m H upW upV p4 qq x1 mm siz rr radius
 have r0:=non q x m
 have r1:r q x m≤1:=by linarith [rr.1]
 have xpos:0<x m:=by linarith
 have mp:0<(m:ℝ):=by exact_mod_cast mm
 have amp2:(amp x m)^2≤((m+1:ℕ):ℝ):=by
   unfold amp;rw [div_pow,sq_sqrt mp.le]
   apply (div_le_iff₀ (sq_pos_of_pos xpos)).mpr
   push_cast;nlinarith [mul_nonneg mp.le (sub_nonneg.mpr (show 1≤(x m)^2 from one_le_pow₀ x1))]
 have radius':r q x m*(amp x m)^2*J≤1:=by
   have a1:=mul_le_mul_of_nonneg_left amp2 r0
   have a2:=mul_le_mul_of_nonneg_right a1 (abs_nonneg J)
   have a3:=mul_le_mul_of_nonneg_left (le_abs_self J) (mul_nonneg r0 (sq_nonneg (amp x m)))
   change θ q x m*|J|<1 at radius
   unfold θ at radius;nlinarith only [a3,a2,radius]
 obtain ⟨ag,cls⟩:=adm (p m) (r q x m) (amp x m) r0 rr.1 (FractionalCalibration.budget mm xpos q) radius'
 let σ:=actualScale W a (r q x m) (amp x m)
 have σp:0<σ:=lt_of_lt_of_le zero_lt_one (actualScale_lower W a r0 _)
 refine ⟨_,_,ag,cls,?_⟩
 have up:(p m:ℝ)*max (t W a q x m) (t V a q x m)≤2:=by
   rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _)];exact max_le upW upV
 have bound:=PairedRectangleBound.bound (m+1) (p m) s (by omega) p4 W V a r0 r1 σp (amp x m) (x m) x1 rr.2 siz gaussianIdentity ag
 have E₁:(1-r q x m).toNNReal=⟨1-r q x m,sub_nonneg.mpr r1⟩:=Real.toNNReal_of_nonneg (sub_nonneg.mpr r1)
 have E₂:(r q x m).toNNReal=⟨r q x m,r0⟩:=Real.toNNReal_of_nonneg r0
 unfold t at up;rw [E₁,E₂] at up
 specialize bound up
 apply le_trans _ bound
 let b:=tailScale (m+1) (p m) q
 have bp:0<b:=by
   unfold b tailScale
   have ep:0<ell (p m):=by unfold ell;linarith [log_nonneg (show (1:ℝ)≤p m by exact_mod_cast (show 1≤p m by omega))]
   positivity
 have qp:0<Q (x m):=CriticalProducts.gaussian_survival_pos _
 change c<exp (-4)/2*(θ q x m/b*((1-r q x m)^m*
   |F W a x m/Q (x m)-F V a x m/Q (x m)|-MarkWindow.K*θ q x m)) at H
 have HH:=mul_lt_mul_of_pos_right H bp
 change c*b≤_
 apply HH.le.trans
 apply le_of_eq
 rw [←sub_div,abs_div,abs_of_pos qp]
 have pe:(p m:ℝ)=(Q (x m))⁻¹:=by apply (mul_left_inj' qp.ne').mp;rw [qq,inv_mul_cancel₀ qp.ne']
 rw [pe]
 simp only [Nat.add_sub_cancel,θ,MarkWindow.K,F,ν,amp]
 field_simp [bp.ne',qp.ne'];rw [show exp (2:ℝ)=exp 1^2 by rw [←exp_nat_mul];norm_num];ring
end
end SelfNormalized.FractionalLower
#print axioms SelfNormalized.FractionalLower.lower
