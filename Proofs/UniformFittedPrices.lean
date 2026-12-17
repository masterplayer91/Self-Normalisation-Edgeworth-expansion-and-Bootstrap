import JointPhysicalGaussian
import OmissionMeasurability
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200

def parentContrast {p:ℕ}(j C:ℝ)(q c:FisherState p→ℝ)(k:FisherState p→Tensor p 4)
    (g:FisherState p→Slots p 3→Slots p 3→ℝ)(e:Nuisance p):PathDomain p→ℝ:=
  fittedContrast j e.1 e.2.1 q e.2.2 C (fun S=>c (S,e.2.2)) (fun S=>k (S,e.2.2)) (fun S=>g (S,e.2.2))

/-- A common omission tolerance and a common constant for separate unbounded
row directions and all growing-sample empirical parents in a specified compact
set of regular reference scatter/precision/level triples. -/
theorem uniform_fitted_price {p:ℕ}(i l:ℕ)(j C:ℝ)(q c:FisherState (p+1)→ℝ)
    (k:FisherState (p+1)→Tensor (p+1) 4)(g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (K:Set (Nuisance (p+1)))(hK:IsCompact K)
    (diag:∀e∈K,∀u,e.1 u u=1)(hd:∀e∈K,0<Matrix.det e.2.1)
    (qp:∀e∈K,0<q (e.1,e.2.2))(cap:∀e∈K,q (e.1,e.2.2)<C)
    (qr:ContDiff ℝ (i+l+1:ℕ) q)(cr:ContDiff ℝ (i+l+1:ℕ) c)
    (kr:∀u,ContDiff ℝ (i+l+1:ℕ) (fun s=>k s u))(gr:∀u v,ContDiff ℝ (i+l+1:ℕ) (fun s=>g s u v)):
    ∃L:ℝ,0≤L ∧ ∀ᶠ z:ℝ in 𝓝 0,∀e∈K,∀x y s t:Vec (p+1),∀b d:Bool,
      let D:=parentContrast j C q c k g e
      let v:PairRow (p+1):=(chosenRow e.1 x s b,chosenRow e.1 y t d)
      |paramRows i l D (z,v)-paramRows i l D (0,v)|≤L * |z| * (rowRadius e.1 x s)^i*(rowRadius e.1 y t)^l:=by
  let Z:=fun _:FisherState (p+1)=>(0:ℝ)
  let Zk:=fun _:FisherState (p+1)=> (0:Tensor (p+1) 4)
  let Zg:=fun _:FisherState (p+1)=> (0:Slots (p+1) 3→Slots (p+1) 3→ℝ)
  let F:=fun u:ParamPath (p+1)=>jointReference j C q c k g u-jointReference j C q Z Zk Zg u
  let V:=closedBall (0:PairRow (p+1)) 1
  let S:=K ×ˢ V
  have hS:IsCompact S:=hK.prod (isCompact_closedBall ..)
  have reg(u:Nuisance (p+1)×PairRow (p+1))(inU:u∈S):ContDiffAt ℝ (i+l+1:ℕ) F (((0,u),0),0):=by
    have hk:u.1∈K:=inU.1
    have fr:=joint_reference_regular (i+l+1) (by omega) j C q c k g u.1 u.2 (diag _ hk) (hd _ hk) (qp _ hk) (cap _ hk) qr.continuous cr.continuous
      (fun u=>(kr u).continuous) (fun u v=>(gr u v).continuous) qr.contDiffAt cr.contDiffAt
      (fun u=>(kr u).contDiffAt) (fun u v=>(gr u v).contDiffAt)
    have zr:=joint_reference_regular (i+l+1) (by omega) j C q Z Zk Zg u.1 u.2 (diag _ hk) (hd _ hk) (qp _ hk) (cap _ hk) qr.continuous continuous_const
      (fun _=>continuous_const) (fun _ _=>continuous_const) qr.contDiffAt contDiffAt_const (fun _=>contDiffAt_const) (fun _ _=>contDiffAt_const)
    exact fr.sub zr
  obtain ⟨L,Lp,bd⟩:=uniform_omission_variation i l S hS reg
  have good:∀ᶠ z:ℝ in 𝓝 0,∀u∈S,ContDiffAt ℝ (i+l:ℕ) F (((z,u),0),0):=by
    apply hS.eventually_forall_of_forall_eventually;intro u hu
    have t:Continuous (fun w:ℝ×(Nuisance (p+1)×PairRow (p+1))=>((w,(0:ℝ)),(0:ℝ))):=(continuous_id.prodMk continuous_const).prodMk continuous_const
    have nn:(↑(i+l:ℕ):WithTop ℕ∞)≠∞:=by generalize (i+l:ℕ)=j;simp
    have r:ContDiffAt ℝ (i+l:ℕ) F (((0,u),0),0):=(reg u hu).of_le (by exact_mod_cast (show i+l ≤ i+l+1 by omega))
    exact t.continuousAt.tendsto.eventually (r.eventually nn)
  have sc(z b d:ℝ)(e:Nuisance (p+1))(v:PairRow (p+1))
      (sm:ContDiffAt ℝ (i+l:ℕ) F (((z,(e,v)),0),0)):
      paramRows i l (parentContrast j C q c k g e) (z,dilatePair b d v)=b^i*d^l*paramRows i l F (z,(e,v)):=by
    let f:=fun w:RowPlane=>F (((z,(e,v)),w.1),w.2)
    have arr:ContDiff ℝ (i+l:ℕ) (fun w:RowPlane=>(((z,(e,v)),w.1),w.2)):=(contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    have sf:ContDiffAt ℝ (i+l:ℕ) f 0:=ContDiffAt.comp (g:=F) (f:=fun w:RowPlane=>(((z,(e,v)),w.1),w.2)) 0 sm arr.contDiffAt
    have step(w:RowPlane):parentContrast j C q c k g e (dilationA z b d v w)=f (b*w.1,d*w.2):=by
      change fittedContrast j e.1 e.2.1 q e.2.2 C _ _ _ (dilationA z b d v w)=_
      unfold fittedContrast;rw [ordinate_dilate,ordinate_dilate];rfl
    exact (coefficient_congr i l (Eventually.of_forall step)).trans (coefficient_rescale i l f sf b d)
  refine ⟨L,Lp,?_⟩
  filter_upwards [bd,good] with z hz hreg
  intro e he x y s t b d D v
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
  change |paramRows i l (parentContrast j C q c k g e) (z,v)-paramRows i l (parentContrast j C q c k g e) (0,v)|≤_
  rw [s₁,s₂,←mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (pow_nonneg af _) (pow_nonneg df _))]
  calc
    _≤(a^i*d^l)*(L*|z|):=mul_le_mul_of_nonneg_left (hz (e,vx) hv) (mul_nonneg (pow_nonneg af _) (pow_nonneg df _))
    _=L * |z| * (rowRadius e.1 x s)^i*(rowRadius e.1 y t)^l:=by dsimp [a,d];ring

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.uniform_fitted_price
