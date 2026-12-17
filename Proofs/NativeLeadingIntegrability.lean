import UniformLeadingJets
import NativePackedBudget
open Real Set MeasureTheory Finset Matrix Filter
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube BootstrapInterpolation
set_option maxHeartbeats 700000
set_option maxRecDepth 1500

def coupledRow {p:ℕ}(R:Entries p)(A:Mat p)(b:Bool)(x:Vec p×Vec p):RawRow p:=chosenRow R x.1 (A.mulVec x.2) b

theorem coupled_row_cont {p:ℕ}(R:Entries p)(A:Mat p)(b:Bool):Continuous (coupledRow R A b):=by
  change Continuous (fun x:Vec p×Vec p=>chosenRow R x.1 (A.mulVec x.2) b)
  cases b
  · change Continuous (fun x:Vec p×Vec p=>(A.mulVec x.2,R,(0:Tensor p 3),(0:Tensor p 4)))
    have cf:Continuous (fun x:Vec p×Vec p=>A.mulVec x.2):=by unfold Matrix.mulVec dotProduct;fun_prop
    exact cf.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_const))
  · change Continuous (fun x:Vec p×Vec p=>(x.1,(fun i j:Fin p=>x.1 i*x.1 j),mark 3 x.1,mark 4 x.1))
    have sc:Continuous (fun x:Vec p×Vec p=>fun i j:Fin p=>x.1 i*x.1 j):=by fun_prop
    have mk(d:ℕ):Continuous (fun x:Vec p×Vec p=>mark d x.1):=by unfold mark;fun_prop
    exact continuous_fst.prodMk (sc.prodMk ((mk 3).prodMk (mk 4)))

theorem coupled_radius_sixth {p:ℕ}[NeZero p]:
    ∃K:ℝ,0<K ∧ ∀(P:RowLaw p){M:ℝ},0≤M→standardRows P→momentBound P 6 M→∀(A:Mat p),A*A.transpose=correl P→
    let μ:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    let w:=fun x:Vec p×Vec p=>rowRadius (A*A.transpose) x.1 (A.mulVec x.2)
    (∀i:ℕ,i≤6→Integrable (fun x=>w x^i) μ) ∧ (∫x,w x^6 ∂μ)≤K*(1+M):=by
  obtain ⟨L,B,lp,bp,env⟩:=product_sixth_envelope p
  let C:=2+(p:ℝ)
  have cp:0<C:=by dsimp [C];positivity
  refine ⟨C^6*B,by positivity,?_⟩
  intro P M mp std mom A fac μ w
  have dg(i):(A*A.transpose) i i=1:=by rw [fac];exact (std i).2
  obtain ⟨_,nr,bd⟩:=gram_bounds A dg
  have r:‖(fun i j=>(A*A.transpose) i j)‖≤1:=(pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i=>(pi_norm_le_iff_of_nonneg zero_le_one).mpr (nr i))
  have we(x:Vec p×Vec p):0≤w x:=(zero_le_one.trans (bounded_dilated_choice _ x.1 (A.mulVec x.2) false).1)
  have grow(x:Vec p×Vec p):w x≤C*productEnvelope x:=by
    dsimp only [w,C,rowRadius,productEnvelope];nlinarith only [r,bd x.2,norm_nonneg x.1,norm_nonneg x.2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (norm_nonneg x.1),Nat.cast_nonneg (α:=ℝ) p]
  have iw:Continuous w:=by dsimp [w,rowRadius,Matrix.mulVec,dotProduct];fun_prop
  obtain ⟨ew,_,ec⟩:=env P mp std mom
  have ints(i:ℕ)(ir:i≤6):Integrable (fun x=>w x^i) μ:=by
    apply ((ew i ir).const_mul (C^i)).mono' ((iw.pow i).measurable.aestronglyMeasurable)
    filter_upwards with x;rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (we x) _),←mul_pow]
    exact pow_le_pow_left₀ (we x) (grow x) i
  refine ⟨ints,?_⟩
  calc
    (∫x,w x^6 ∂μ) ≤∫x,C^6*(productEnvelope x)^6 ∂μ:= by
      apply integral_mono (ints _ le_rfl) ((ew _ le_rfl).const_mul _)
      intro x;change w x^6≤C^6*productEnvelope x^6;rw [←mul_pow];exact pow_le_pow_left₀ (we x) (grow x) 6
    _≤_:=by rw [integral_const_mul,mul_assoc];exact mul_le_mul_of_nonneg_left ec (pow_nonneg cp.le _)

theorem native_leading_integrability {p:ℕ}(i l:ℕ)(il:i≤6)(ll:l≤6)(j C:ℝ)
    (q c:FisherState (p+1)→ℝ)(k:FisherState (p+1)→Tensor (p+1) 4)(g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (K:Set (Nuisance (p+1)))(hK:IsCompact K)
    (diag:∀e∈K,∀u,e.1 u u=1)(hd:∀e∈K,0<Matrix.det e.2.1)
    (qp:∀e∈K,0<q (e.1,e.2.2))(cap:∀e∈K,q (e.1,e.2.2)<C)
    (qr:ContDiff ℝ (i+l+1:ℕ) q)(cr:ContDiff ℝ (i+l+1:ℕ) c)(kr:∀u,ContDiff ℝ (i+l+1:ℕ) (fun v=>k v u))(gr:∀u w,ContDiff ℝ (i+l+1:ℕ) (fun v=>g v u w)):
    ∀ᶠ z:ℝ in 𝓝 0,∀e∈K,∀(P:RowLaw (p+1)){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
    ∀(A:Mat (p+1)),A*A.transpose=correl P→(A*A.transpose:Entries (p+1))=e.1→∀b d:Bool,
    let μ:=(P:Measure (Vec (p+1))).prod (Occupancy.gaussianColumn (p+1))
    let J:=leadingReference j C q c k g e
    let v:=coupledRow e.1 A
    let v0:=chosenRow e.1 0 0 false
    Integrable (fun x=>paramRows i l J (z,(v b x,v0))) μ ∧
    Integrable (fun x:(_×_)×(_×_)=>paramRows i l J (z,(v b x.1,v d x.2))) (μ.prod μ):=by
  obtain ⟨B,bp,pr⟩:=uniform_retained_jet_price i l j C q c k g K hK diag hd qp cap qr cr kr gr
  have ct:=uniform_retained_jet_continuity i l j C q c k g K hK diag hd qp cap qr cr kr gr
  filter_upwards [pr,ct] with z hz hct
  intro e he P M mp std mom A fac same b d μ J v v0
  let w:=fun x:Vec (p+1)×Vec (p+1)=>rowRadius e.1 x.1 (A.mulVec x.2)
  obtain ⟨_,_,rad⟩:=coupled_radius_sixth (p:=p+1)
  obtain ⟨inte,_⟩:=rad P mp std mom A fac
  rw [same] at inte
  have iw(t:ℕ)(ht:t≤6):Integrable (fun x=>w x^t) μ:=inte t ht
  let H:=B+B*|z|
  have bd(x y s t:Vec (p+1))(b d:Bool):
      |paramRows i l J (z,(chosenRow e.1 x s b,chosenRow e.1 y t d))|≤H*(rowRadius e.1 x s^i*rowRadius e.1 y t^l):=by
    obtain ⟨v,pv⟩:=hz e he x y s t b d
    change |_ - _|≤_ at pv
    have a:=abs_sub_abs_le_abs_sub (paramRows i l J (z,(chosenRow e.1 x s b,chosenRow e.1 y t d))) (paramRows i l J (0,(chosenRow e.1 x s b,chosenRow e.1 y t d)))
    dsimp only [H];nlinarith only [v,pv,a]
  have cj:=hct e he
  constructor
  · let L:=H*(rowRadius e.1 0 0)^l
    have cf:Continuous (fun x=>paramRows i l J (z,(v b x,v0))):=
      cj.comp ((coupled_row_cont e.1 A b).prodMk continuous_const)
    apply ((iw i il).const_mul L).mono' cf.measurable.aestronglyMeasurable
    filter_upwards with x
    change |paramRows i l J (z,(v b x,v0))|≤L*w x^i
    exact (bd x.1 0 (A.mulVec x.2) 0 b false).trans_eq (by dsimp [L,w];ring)
  · have cf:Continuous (fun x:(_×_)×(_×_)=>paramRows i l J (z,(v b x.1,v d x.2))):=
      cj.comp (((coupled_row_cont e.1 A b).comp continuous_fst).prodMk ((coupled_row_cont e.1 A d).comp continuous_snd))
    apply (((iw i il).mul_prod (iw l ll)).const_mul H).mono' cf.measurable.aestronglyMeasurable
    filter_upwards with x
    exact bd x.1.1 x.2.1 (A.mulVec x.1.2) (A.mulVec x.2.2) b d
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_leading_integrability
