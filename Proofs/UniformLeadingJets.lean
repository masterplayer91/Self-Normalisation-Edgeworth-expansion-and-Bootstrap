import UniformPlainPrices
import OmissionMeasurability
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200

def leadingReference {p:ℕ}(j C:ℝ)(q c:FisherState p→ℝ)(k:FisherState p→Tensor p 4)(g:FisherState p→Slots p 3→Slots p 3→ℝ)(e:Nuisance p):PathDomain p→ℝ:=
  referenceOrdinate j e.1 e.2.1 q e.2.2 C (fun S=>c (S,e.2.2)) (fun S=>k (S,e.2.2)) (fun S=>g (S,e.2.2))

theorem uniform_retained_jet_price {p:ℕ}(i l:ℕ)(j C:ℝ)(q:FisherState (p+1)→ℝ)(c:FisherState (p+1)→ℝ)(k:FisherState (p+1)→Tensor (p+1) 4)(g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (K:Set (Nuisance (p+1)))(hK:IsCompact K)
    (diag:∀e∈K,∀u,e.1 u u=1)(hd:∀e∈K,0<Matrix.det e.2.1)
    (qp:∀e∈K,0<q (e.1,e.2.2))(cap:∀e∈K,q (e.1,e.2.2)<C)
    (qr:ContDiff ℝ (i+l+1:ℕ) q)(cr:ContDiff ℝ (i+l+1:ℕ) c)(kr:∀u,ContDiff ℝ (i+l+1:ℕ) (fun v=>k v u))(gr:∀u w,ContDiff ℝ (i+l+1:ℕ) (fun v=>g v u w)):
    ∃L:ℝ,0≤L ∧ ∀ᶠ z:ℝ in 𝓝 0,∀e∈K,∀x y s t:Vec (p+1),∀b d:Bool,
      let D:=leadingReference j C q c k g e
      let v:PairRow (p+1):=(chosenRow e.1 x s b,chosenRow e.1 y t d)
      let w:=(rowRadius e.1 x s)^i*(rowRadius e.1 y t)^l
      |paramRows i l D (0,v)| ≤ L*w ∧ |paramRows i l D (z,v)-paramRows i l D (0,v)|≤L*|z| *w:=by
  let F:=jointReference j C q c k g
  let V:=closedBall (0:PairRow (p+1)) 1
  let S:=K ×ˢ V
  have hS:IsCompact S:=hK.prod (isCompact_closedBall ..)
  have reg(u:Nuisance (p+1)×PairRow (p+1))(inU:u∈S):ContDiffAt ℝ (i+l+1:ℕ) F (((0,u),0),0):=by
    have hk:u.1∈K:=inU.1
    exact joint_reference_regular (i+l+1) (by omega) j C q c k g u.1 u.2 (diag _ hk) (hd _ hk) (qp _ hk) (cap _ hk) qr.continuous cr.continuous
      (fun i=>(kr i).continuous) (fun i j=>(gr i j).continuous) qr.contDiffAt cr.contDiffAt (fun i=>(kr i).contDiffAt) (fun i j=>(gr i j).contDiffAt)
  let anchorVal:=fun u:Nuisance (p+1)×PairRow (p+1)=>paramRows i l F (0,u)
  have co:ContinuousOn anchorVal S:=by
    intro u hu
    have l:ContDiffAt ℝ 1 (paramRows i l F) (0,u):=param_rows_local i l 1 _ (reg u hu)
    exact (l.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨B,bound⟩:=hS.exists_bound_of_continuousOn co
  obtain ⟨L,Lp,bd⟩:=uniform_omission_variation i l S hS reg
  have good:∀ᶠ z:ℝ in 𝓝 0,∀u∈S,ContDiffAt ℝ (i+l:ℕ) F (((z,u),0),0):=by
    apply hS.eventually_forall_of_forall_eventually;intro u hu
    have t:Continuous (fun w:ℝ×(Nuisance (p+1)×PairRow (p+1))=>((w,(0:ℝ)),(0:ℝ))):=(continuous_id.prodMk continuous_const).prodMk continuous_const
    have nn:(↑(i+l:ℕ):WithTop ℕ∞)≠∞:=by generalize (i+l:ℕ)=j;simp
    have r:ContDiffAt ℝ (i+l:ℕ) F (((0,u),0),0):=(reg u hu).of_le (by exact_mod_cast (show i+l ≤ i+l+1 by omega))
    exact t.continuousAt.tendsto.eventually (r.eventually nn)
  have sc(z b d:ℝ)(e:Nuisance (p+1))(v:PairRow (p+1))
      (sm:ContDiffAt ℝ (i+l:ℕ) F (((z,(e,v)),0),0)):
      paramRows i l (leadingReference j C q c k g e) (z,dilatePair b d v)=b^i*d^l*paramRows i l F (z,(e,v)):=by
    let f:=fun w:RowPlane=>F (((z,(e,v)),w.1),w.2)
    have arr:ContDiff ℝ (i+l:ℕ) (fun w:RowPlane=>(((z,(e,v)),w.1),w.2)):=(contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    have sf:ContDiffAt ℝ (i+l:ℕ) f 0:=ContDiffAt.comp (g:=F) (f:=fun w:RowPlane=>(((z,(e,v)),w.1),w.2)) 0 sm arr.contDiffAt
    have step(w:RowPlane):leadingReference j C q c k g e (dilationA z b d v w)=f (b*w.1,d*w.2):=by
      exact ordinate_dilate j z b d e.1 e.2.1 q e.2.2 C (fun S=>c (S,e.2.2)) (fun S=>k (S,e.2.2)) (fun S=>g (S,e.2.2)) v w
    exact (coefficient_congr i l (Eventually.of_forall step)).trans (coefficient_rescale i l f sf b d)
  refine ⟨max L B,Lp.trans (le_max_left ..),?_⟩
  filter_upwards [bd,good] with z hz hreg
  intro e he x y s t b d D v w
  obtain ⟨bp,X,Xs,Xr⟩:=bounded_dilated_choice e.1 x s b
  obtain ⟨dp,Y,Ys,Yr⟩:=bounded_dilated_choice e.1 y t d
  let vx:PairRow (p+1):=(X,Y)
  have hv:(e,vx)∈S:=⟨he,mem_closedBall_zero_iff.mpr (max_le Xs Ys)⟩
  have same:dilatePair (rowRadius e.1 x s) (rowRadius e.1 y t) vx=v:=Prod.ext Xr Yr
  let a:=rowRadius e.1 x s
  let d:=rowRadius e.1 y t
  have af:0≤a:=zero_le_one.trans bp;have df:0≤d:=zero_le_one.trans dp
  have s₁:=sc z a d e vx (hreg _ hv)
  have s₂:=sc 0 a d e vx ((reg _ hv).of_le (by exact_mod_cast (show i+l ≤ i+l+1 by omega)))
  change dilatePair a d vx=v at same
  rw [same] at s₁ s₂
  change |paramRows i l (leadingReference j C q c k g e) (0,v)|≤max L B*(a^i*d^l) ∧ _
  have prod:0≤a^i*d^l:=mul_nonneg (pow_nonneg af _) (pow_nonneg df _)
  constructor
  · rw [s₂,abs_mul,abs_of_nonneg prod,mul_comm]
    apply mul_le_mul_of_nonneg_right _ prod
    exact (bound (e,vx) hv).trans (le_max_right ..)
  · change |paramRows i l (leadingReference j C q c k g e) (z,v)-paramRows i l (leadingReference j C q c k g e) (0,v)|≤max L B*|z| *(a^i*d^l)
    rw [s₁,s₂,←mul_sub,abs_mul,abs_of_nonneg prod,mul_comm]
    apply mul_le_mul_of_nonneg_right _ prod
    exact (hz (e,vx) hv).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))

private theorem dilate_comp {p:ℕ}(c d:ℝ)(v:RawRow p):
    dilateRow c (dilateRow d v)=dilateRow (c*d) v:=by
  simp only [dilateRow,smul_smul,mul_pow]
private theorem norm_normalized {p:ℕ}(v:RawRow p){c:ℝ}(c1:1≤c)(cv:‖v‖≤c):
    ‖dilateRow c⁻¹ v‖≤1:=by
  have cp:0<c:=zero_lt_one.trans_le c1
  have small {E:Type}[SeminormedAddCommGroup E][NormedSpace ℝ E](t:E)(j:ℕ)(j1:1≤j)(tc:‖t‖≤c):
      ‖c⁻¹^j • t‖≤1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (inv_pos.mpr cp) _),inv_pow,inv_mul_le_one₀ (pow_pos cp _)]
    exact tc.trans (by simpa using pow_le_pow_right₀ c1 j1)
  have v1:=norm_fst_le v;have v2:=norm_snd_le v
  have c2:‖v.2‖≤c:=v2.trans cv
  have c3:‖v.2.2‖≤c:=(norm_snd_le _).trans c2
  change max ‖c⁻¹ • v.1‖ (max ‖c⁻¹^2 • v.2.1‖ (max ‖c⁻¹^3 • v.2.2.1‖ ‖c⁻¹^4 • v.2.2.2‖))≤1
  exact max_le (by simpa only [pow_one] using small v.1 1 le_rfl (v1.trans cv))
     (max_le (small v.2.1 2 (by decide) ((norm_fst_le _).trans c2)) (max_le
        (small v.2.2.1 3 (by decide) ((norm_fst_le _).trans c3))
        (small v.2.2.2 4 (by decide) ((norm_snd_le _).trans c3))))

theorem uniform_retained_jet_continuity {p:ℕ}(i l:ℕ)(j C:ℝ)(q:FisherState (p+1)→ℝ)(c:FisherState (p+1)→ℝ)(k:FisherState (p+1)→Tensor (p+1) 4)(g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (K:Set (Nuisance (p+1)))(hK:IsCompact K)
    (diag:∀e∈K,∀u,e.1 u u=1)(hd:∀e∈K,0<Matrix.det e.2.1)
    (qp:∀e∈K,0<q (e.1,e.2.2))(cap:∀e∈K,q (e.1,e.2.2)<C)
    (qr:ContDiff ℝ (i+l+1:ℕ) q)(cr:ContDiff ℝ (i+l+1:ℕ) c)(kr:∀u,ContDiff ℝ (i+l+1:ℕ) (fun v=>k v u))(gr:∀u w,ContDiff ℝ (i+l+1:ℕ) (fun v=>g v u w)):
    ∀ᶠ z:ℝ in 𝓝 0,∀e∈K,Continuous (fun v=>paramRows i l (leadingReference j C q c k g e) (z,v)):=by
  let F:=jointReference j C q c k g
  let V:=closedBall (0:PairRow (p+1)) 1
  let S:=K ×ˢ V
  have hS:IsCompact S:=hK.prod (isCompact_closedBall ..)
  have reg(u:Nuisance (p+1)×PairRow (p+1))(inU:u∈S):ContDiffAt ℝ (i+l+1:ℕ) F (((0,u),0),0):=by
    have hk:u.1∈K:=inU.1
    exact joint_reference_regular (i+l+1) (by omega) j C q c k g u.1 u.2 (diag _ hk) (hd _ hk) (qp _ hk) (cap _ hk) qr.continuous cr.continuous
      (fun i=>(kr i).continuous) (fun i j=>(gr i j).continuous) qr.contDiffAt cr.contDiffAt (fun i=>(kr i).contDiffAt) (fun i j=>(gr i j).contDiffAt)
  have good:∀ᶠ z:ℝ in 𝓝 0,∀u∈S,ContDiffAt ℝ (i+l+1:ℕ) F (((z,u),0),0):=by
    apply hS.eventually_forall_of_forall_eventually;intro u hu
    have t:Continuous (fun w:ℝ×(Nuisance (p+1)×PairRow (p+1))=>((w,(0:ℝ)),(0:ℝ))):=(continuous_id.prodMk continuous_const).prodMk continuous_const
    have nn:(↑(i+l+1:ℕ):WithTop ℕ∞)≠∞:=by generalize (i+l+1:ℕ)=j;simp
    have r:=reg u hu
    exact t.continuousAt.tendsto.eventually (r.eventually nn)
  filter_upwards [good] with z hz
  intro e he
  let J:=leadingReference j C q c k g e
  have hz'(u:PairRow (p+1))(hu:u∈V):ContDiffAt ℝ (i+l+1:ℕ) J (((z,u),0),0):=by
    let φ:=fun w:PathDomain (p+1)=>(((w.1.1.1,(e,w.1.1.2)),w.1.2),w.2)
    have sm:ContDiff ℝ (i+l+1:ℕ) φ:=(((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_const.prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))).prodMk (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
    exact ContDiffAt.comp (g:=F) (f:=φ) (((z,u),0),0) (hz (e,u) ⟨he,hu⟩) sm.contDiffAt
  have sc(a b d:ℝ)(v:PairRow (p+1))(w:RowPlane):J (dilationA a b d v w)=J (dilationB a b d v w):=
    ordinate_dilate j a b d _ _ q _ C _ _ _ v w
  apply continuous_iff_continuousAt.2
  intro v
  let c:=2+‖v‖
  have cp:0<c:=by dsimp [c];positivity
  have c1:1≤c:=by dsimp [c];linarith only [norm_nonneg v]
  let w:=fun u:PairRow (p+1)=>dilatePair c⁻¹ c⁻¹ u
  have wc:Continuous w:=by
    unfold w dilatePair dilateRow;fun_prop
  have wk(u:PairRow (p+1))(cu:‖u‖≤c):w u∈V:=by
    rw [mem_closedBall_zero_iff]
    exact max_le (norm_normalized u.1 c1 ((norm_fst_le u).trans cu)) (norm_normalized u.2 c1 ((norm_snd_le u).trans cu))
  have vs:‖v‖<c:=by dsimp [c];linarith
  have cn:ContinuousAt (fun a:PairRow (p+1)=>paramRows i l J (z,w a)) v:=
    ContinuousAt.comp (g:=paramRows i l J) (f:=fun a:PairRow (p+1)=>(z,w a)) (x:=v)
      (param_rows_local i l 1 (z,w v) (hz' (w v) (wk v vs.le))).continuousAt
      (continuousAt_const.prodMk wc.continuousAt)
  have loc: (fun a:PairRow (p+1)=>paramRows i l J (z,a)) =ᶠ[𝓝 v]
        (fun a=>c^i*c^l*paramRows i l J (z,w a)):=by
    filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds vs)] with u hu
    have pair:dilatePair c c (w u)=u:=by simp [w,dilatePair,dilate_comp,cp.ne',dilateRow]
    let f:=fun b:RowPlane=>J (((z,w u),b.1),b.2)
    have arr:ContDiff ℝ (i+l:ℕ) (fun b:RowPlane=>(((z,w u),b.1),b.2)):=(contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    have s₀:ContDiffAt ℝ (i+l:ℕ) J (((z,w u),0),0):=
      (hz' (w u) (wk u (le_of_lt hu))).of_le (by exact_mod_cast (show i+l ≤ i+l+1 by omega))
    have s:ContDiffAt ℝ (i+l:ℕ) f 0:=ContDiffAt.comp (g:=J) (f:=fun b:RowPlane=>(((z,w u),b.1),b.2)) 0 s₀ arr.contDiffAt
    calc
      paramRows i l J (z,u)=paramRows i l J (z,dilatePair c c (w u)):=by rw [pair]
      _=c^i*c^l*paramRows i l J (z,w u):=(coefficient_congr i l (Eventually.of_forall (sc z c c (w u)))).trans (coefficient_rescale i l f s c c)
  exact (continuousAt_const.mul cn).congr_of_eventuallyEq loc

theorem uniform_retained_plane_smooth {p:ℕ}(i l:ℕ)(j C:ℝ)(q:FisherState (p+1)→ℝ)(c:FisherState (p+1)→ℝ)(k:FisherState (p+1)→Tensor (p+1) 4)(g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (K:Set (Nuisance (p+1)))(hK:IsCompact K)
    (diag:∀e∈K,∀u,e.1 u u=1)(hd:∀e∈K,0<Matrix.det e.2.1)
    (qp:∀e∈K,0<q (e.1,e.2.2))(cap:∀e∈K,q (e.1,e.2.2)<C)
    (qr:ContDiff ℝ (i+l+1:ℕ) q)(cr:ContDiff ℝ (i+l+1:ℕ) c)(kr:∀u,ContDiff ℝ (i+l+1:ℕ) (fun v=>k v u))(gr:∀u w,ContDiff ℝ (i+l+1:ℕ) (fun v=>g v u w)):
    ∀ᶠ z:ℝ in 𝓝 0,∀e∈K,∀v:PairRow (p+1),ContDiffAt ℝ (i+l:ℕ) (fun w:RowPlane=>leadingReference j C q c k g e (((z,v),w.1),w.2)) 0:=by
  let F:=jointReference j C q c k g
  let V:=closedBall (0:PairRow (p+1)) 1
  let S:=K ×ˢ V
  have hS:IsCompact S:=hK.prod (isCompact_closedBall ..)
  have reg(u:Nuisance (p+1)×PairRow (p+1))(inU:u∈S):ContDiffAt ℝ (i+l+1:ℕ) F (((0,u),0),0):=by
    have hk:u.1∈K:=inU.1
    exact joint_reference_regular (i+l+1) (by omega) j C q c k g u.1 u.2 (diag _ hk) (hd _ hk) (qp _ hk) (cap _ hk) qr.continuous cr.continuous
      (fun i=>(kr i).continuous) (fun i j=>(gr i j).continuous) qr.contDiffAt cr.contDiffAt (fun i=>(kr i).contDiffAt) (fun i j=>(gr i j).contDiffAt)
  have good:∀ᶠ z:ℝ in 𝓝 0,∀u∈S,ContDiffAt ℝ (i+l+1:ℕ) F (((z,u),0),0):=by
    apply hS.eventually_forall_of_forall_eventually;intro u hu
    have t:Continuous (fun w:ℝ×(Nuisance (p+1)×PairRow (p+1))=>((w,(0:ℝ)),(0:ℝ))):=(continuous_id.prodMk continuous_const).prodMk continuous_const
    have nn:(↑(i+l+1:ℕ):WithTop ℕ∞)≠∞:=by generalize (i+l+1:ℕ)=j;simp
    have r:=reg u hu
    exact t.continuousAt.tendsto.eventually (r.eventually nn)
  filter_upwards [good] with z hz
  intro e he
  let J:=leadingReference j C q c k g e
  have hz'(u:PairRow (p+1))(hu:u∈V):ContDiffAt ℝ (i+l+1:ℕ) J (((z,u),0),0):=by
    let φ:=fun w:PathDomain (p+1)=>(((w.1.1.1,(e,w.1.1.2)),w.1.2),w.2)
    have sm:ContDiff ℝ (i+l+1:ℕ) φ:=(((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_const.prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))).prodMk (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
    exact ContDiffAt.comp (g:=F) (f:=φ) (((z,u),0),0) (hz (e,u) ⟨he,hu⟩) sm.contDiffAt
  have sc(a b d:ℝ)(v:PairRow (p+1))(w:RowPlane):J (dilationA a b d v w)=J (dilationB a b d v w):=
    ordinate_dilate j a b d _ _ q _ C _ _ _ v w
  intro v
  let c:=2+‖v‖
  have cp:0<c:=by dsimp [c];positivity
  have c1:1≤c:=by dsimp [c];linarith only [norm_nonneg v]
  let w:=fun u:PairRow (p+1)=>dilatePair c⁻¹ c⁻¹ u
  have wc:Continuous w:=by
    unfold w dilatePair dilateRow;fun_prop
  have wk(u:PairRow (p+1))(cu:‖u‖≤c):w u∈V:=by
    rw [mem_closedBall_zero_iff]
    exact max_le (norm_normalized u.1 c1 ((norm_fst_le u).trans cu)) (norm_normalized u.2 c1 ((norm_snd_le u).trans cu))
  have vs:‖v‖<c:=by dsimp [c];linarith
  have pair:dilatePair c c (w v)=v:=by simp [w,dilatePair,dilate_comp,cp.ne',dilateRow]
  let φ:=fun t:RowPlane=>(((z,w v),c*t.1),c*t.2)
  have smooth:ContDiff ℝ (i+l:ℕ) φ:=(contDiff_const.prodMk (contDiff_const.mul contDiff_fst)).prodMk (contDiff_const.mul contDiff_snd)
  have atzero:φ 0=(((z,w v),0),0):=by simp [φ]
  have orig:ContDiffAt ℝ (i+l:ℕ) J (φ 0):=by rw [atzero];exact (hz' _ (wk v vs.le)).of_le (by exact_mod_cast (show i+l ≤ i+l+1 by omega))
  have eq:(fun t:RowPlane=>J (((z,v),t.1),t.2))=fun t=>J (φ t):=by
    funext t
    calc J (((z,v),t.1),t.2)=J (dilationA z c c (w v) t):=by simp [dilationA,pair]
         _=J (φ t):=sc z c c (w v) t
  change ContDiffAt ℝ (i+l:ℕ) (fun t:RowPlane=>J (((z,v),t.1),t.2)) 0
  rw [eq];exact ContDiffAt.comp (g:=J) (f:=φ) 0 orig smooth.contDiffAt

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.uniform_retained_jet_continuity
