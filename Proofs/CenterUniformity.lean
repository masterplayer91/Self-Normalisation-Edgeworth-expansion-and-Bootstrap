import FiniteCenterIdentity
import NativeLeadingIntegrability
open Real Set Filter MeasureTheory Finset Matrix
open scoped Topology BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 700000
set_option maxRecDepth 1500

theorem uniform_center_regularity {p:ℕ}(C:ℝ)
    (q c:FisherState (p+1)→ℝ)(k:FisherState (p+1)→Tensor (p+1) 4)(g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (K:Set (Nuisance (p+1)))(hk:IsCompact K)(diag:∀e∈K,∀i,e.1 i i=1)(det:∀e∈K,0<Matrix.det e.2.1)
    (qp:∀e∈K,0<q (e.1,e.2.2))(cap:∀e∈K,q (e.1,e.2.2)<C)
    (qr:ContDiff ℝ 7 q)(cr:ContDiff ℝ 7 c)(kr:∀i,ContDiff ℝ 7 (fun s=>k s i))(gr:∀i j,ContDiff ℝ 7 (fun s=>g s i j)):
    ∀ᶠ z:ℝ in 𝓝 0,∀e∈K,∀(P:RowLaw (p+1)){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
    ∀A:Mat (p+1),A*A.transpose=correl P→(A*A.transpose:Entries (p+1))=e.1→
      let D:=fun j:ℕ=>leadingReference j C q c k g e
      centerIntegrable D P A e.1 z ∧
      (∀v:PairRow (p+1),ContDiffAt ℝ (4:ℕ) (fun w:RowPlane=>D 1 (((z,v),w.1),w.2)) 0) ∧
      (∀v:PairRow (p+1),ContDiffAt ℝ (6:ℕ) (fun w:RowPlane=>D 2 (((z,v),w.1),w.2)) 0):=by
  have i1:=native_leading_integrability 4 0 (by decide) (by decide) 1 C q c k g K hk diag det qp cap (qr.of_le (by decide)) (cr.of_le (by decide))
    (fun i=>(kr i).of_le (by decide)) (fun i j=>(gr i j).of_le (by decide))
  have i2:=native_leading_integrability 3 3 (by decide) (by decide) 2 C q c k g K hk diag det qp cap qr cr kr gr
  have s1:=uniform_retained_plane_smooth 4 0 1 C q c k g K hk diag det qp cap (qr.of_le (by decide)) (cr.of_le (by decide))
    (fun i=>(kr i).of_le (by decide)) (fun i j=>(gr i j).of_le (by decide))
  have s2:=uniform_retained_plane_smooth 3 3 2 C q c k g K hk diag det qp cap qr cr kr gr
  filter_upwards [i1,i2,s1,s2] with z h1 h2 r1 r2
  intro e he P M mp std mom A fac same D
  refine ⟨⟨?_,?_⟩,by simpa [D] using r1 e he,by simpa [D] using r2 e he⟩
  · have a:=(h1 e he P mp std mom A fac same true false).1.sub (h1 e he P mp std mom A fac same false false).1
    simpa [fourthRemainder,CubeTensorMoments.lin,D,rankCoupling,coupledRow] using a
  · have a:=(((h2 e he P mp std mom A fac same true true).2.sub (h2 e he P mp std mom A fac same false true).2).sub
      (h2 e he P mp std mom A fac same true false).2).add (h2 e he P mp std mom A fac same false false).2
    simpa [pairedRemainder,CubeTensorMoments.bil,D,rankCoupling,coupledRow] using a

/-- The finite signed Gaussian center changes by precisely the scalar,
fourth-moment and paired-third-moment response, up to a single sixth moment
times z². The binomial coefficient of the paired term is retained exactly. -/
theorem uniform_finite_center_contrast {p:ℕ}{κ Λ η:ℝ}(kp:0<κ)(Lp:0<Λ)(ep:0<η)(C:ℝ)
    (q c:FisherState (p+1)→ℝ)(k:FisherState (p+1)→Tensor (p+1) 4)(g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (K:Set (Nuisance (p+1)))(hk:IsCompact K)(diag:∀e∈K,∀i,e.1 i i=1)
    (data:∀e∈K,∃A:Mat (p+1),A*A.transpose=Matrix.of e.1 ∧ (Matrix.of e.2.1)*(A*A.transpose)=1 ∧ spectrum (A*A.transpose) κ Λ)
    (lvl:∀e∈K,η<e.2.2 ∧ e.2.2<1-η)(qp:∀e∈K,0<q (e.1,e.2.2))(cap:∀e∈K,q (e.1,e.2.2)<C)
    (ge:∀e∈K,q=ᶠ[𝓝 (e.1,e.2.2)] scatterRadius (p+1))
    (qr:ContDiff ℝ 7 q)(cr:ContDiff ℝ 7 c)(kr:∀i,ContDiff ℝ 7 (fun s=>k s i))(gr:∀i j,ContDiff ℝ 7 (fun s=>g s i j)):
    ∃B:ℝ,0<B ∧ ∀ᶠ z:ℝ in 𝓝 0,∀t∈Icc 0 z,∀e∈K,∀(P:RowLaw (p+1)){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
      ∀A:Mat (p+1),A*A.transpose=correl P→(A*A.transpose:Entries (p+1))=e.1→
      let μ:=rankCoupling P
      let entry:=fun D=>finiteRankCenter D μ Prod.fst (fun w=>A.mulVec w.2) e.1 z t
      let S:=(e.1,e.2.2)
      |entry (fun j:ℕ=>leadingReference j C q c k g e)-entry (fun j:ℕ=>leadingReference j C q 0 0 0 e)-
        finiteCorrection P (c S) (k S) (g S) z t|≤B*(1+M)*z^2:=by
  have det(e)(he:e∈K):0<Matrix.det e.2.1:=by
    obtain ⟨A,_,iv,_⟩:=data e he
    have d:=congrArg Matrix.det iv;simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at d
    change Matrix.det e.2.1*(A.det*A.det)=1 at d
    apply lt_of_not_ge;intro n;linarith only [mul_nonpos_of_nonpos_of_nonneg n (mul_self_nonneg A.det),d]
  obtain ⟨L,lp,un⟩:=uniform_integrated_native_response (Ω:=RankDraw (p+1)) kp Lp ep C q c k g K hk diag data lvl qp cap ge qr cr kr gr
  have full:=uniform_center_regularity C q c k g K hk diag det qp cap qr cr kr gr
  have bare:=uniform_center_regularity C q 0 0 0 K hk diag det qp cap qr contDiff_const (fun _=>contDiff_const) (fun _ _=>contDiff_const)
  obtain ⟨V,vp,rad⟩:=coupled_radius_sixth (p:=p+1)
  refine ⟨1+L*(1+V),by positivity,?_⟩
  filter_upwards [un,full,bare] with z ub hf hg
  intro t ht e he P M mp std mom A fac same μ entry S
  let F:=fun j:ℕ=>leadingReference j C q c k g e
  let G:=fun j:ℕ=>leadingReference j C q 0 0 0 e
  obtain ⟨fint,f1,f2⟩:=hf e he P mp std mom A fac same
  obtain ⟨gint,g1,g2⟩:=hg e he P mp std mom A fac same
  obtain ⟨im,bd⟩:=rad P mp std mom A fac
  rw [same] at im bd
  let r:=fun z:RankDraw (p+1)=>rowRadius e.1 z.1 (A.mulVec z.2)
  let kk:=fun S:Entries (p+1)=>k (S,e.2.2)
  let gg:=fun S:Entries (p+1)=>g (S,e.2.2)
  have eq:=finite_center_identity P mom A e.1 F G z t (c S) kk gg fint gint
      (fun v=>param_subtract 4 0 _ _ _ (f1 v) (g1 v)) (fun v=>param_subtract 3 3 _ _ _ (f2 v) (g2 v))
  have target:=ub t ht e he μ inferInstance Prod.fst (fun w=>A.mulVec w.2) (im 6 le_rfl)
  change |finiteRankCenter F μ _ _ _ _ _-finiteRankCenter G μ _ _ _ _ _-finiteCorrection P _ _ _ _ _|≤_
  rw [eq]
  have sameD(j:ℕ):(fun w=>F j w-G j w)=parentContrast j C q c k g e:=rfl
  simp only [sameD,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  have eq0:F 0 (((z,0),0),0)-G 0 (((z,0),0),0)=parentContrast 0 C q c k g e (((z,0),0),0):=by simpa only [Nat.cast_zero] using congrFun (sameD 0) (((z,0),0),0)
  rw [eq0]
  apply target.trans
  change L*z^2*(1+∫x,r x^6 ∂μ)≤_
  change (∫x,r x^6 ∂μ)≤V*(1+M) at bd
  have bound:1+(∫x,r x^6 ∂μ)≤(1+V)*(1+M):=by linarith only [bd,mp]
  have b:=mul_le_mul_of_nonneg_left bound (mul_nonneg lp (sq_nonneg z))
  nlinarith only [b,sq_nonneg z,mul_nonneg mp (sq_nonneg z)]

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.uniform_finite_center_contrast
