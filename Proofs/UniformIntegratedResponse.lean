import UniformBaselinePrice
import IntegratedFittedPrices
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 850000
set_option maxRecDepth 1800

private theorem signed_remainder_integral {Ω:Type*}[MeasurableSpace Ω]{p:ℕ}(R:Entries p)(D₁ D₂:PathDomain p→ℝ)(k:Fourth p)(g:Paired p)
    {B z t:ℝ}(bp:0≤B)(ht:t∈Icc 0 z)(μ:Measure Ω)[IsProbabilityMeasure μ](X Y:Ω→Vec p)
    (im:Integrable (fun u:Ω=>(rowRadius R (X u) (Y u))^6) μ)
    (hz:∀x y s t:Vec p,∀b e:Bool,
      let v:PairRow p:=(chosenRow R x s b,chosenRow R y t e)
      |paramRows 4 0 D₁ (z,v)-lin (k R) (upperMark 4 x b)|≤B * |z| * (rowRadius R x s)^4 ∧
      |paramRows 3 3 D₂ (z,v)-(CubeTensorMoments.bil (g R) (upperMark 3 x b) (upperMark 3 y e)+
        CubeTensorMoments.bil (g R) (upperMark 3 y e) (upperMark 3 x b))| ≤
        B * |z| * (rowRadius R x s)^3*(rowRadius R y t)^3):
    |z*(∫u,fourthRemainder D₁ R k z (X u) (Y u) ∂μ)+
       t*(∫v,pairedRemainder D₂ R g z (X v.1) (X v.2) (Y v.1) (Y v.2) ∂μ.prod μ)|≤
         (3*(4*B))*z^2*(∫u,(rowRadius R (X u) (Y u))^6 ∂μ):=by
  let r:=fun u:Ω=>rowRadius R (X u) (Y u)
  have zp:0≤z:=ht.1.trans ht.2
  have absz:|z|=z:=abs_of_nonneg zp
  have r1(u):1≤r u:=(bounded_dilated_choice R (X u) (Y u) true).1
  apply integrated_omission_bound μ r r1 im _ _ (show 0≤4*B by positivity) zp ht.1 ht.2
  · intro u
    have f:=(hz (X u) 0 (Y u) 0 true false).1
    have h:=(hz (X u) 0 (Y u) 0 false false).1
    rw [absz] at f h
    unfold fourthRemainder
    apply (abs_sub ..).trans
    have nn:0≤B*z*r u^4:=by positivity
    apply (add_le_add f h).trans
    change B*z*r u^4+B*z*r u^4≤4*B*z*r u^4
    linarith only [nn]
  · intro v
    have F(b e:Bool):=(hz (X v.1) (X v.2) (Y v.1) (Y v.2) b e).2
    simp_rw [absz] at F
    let d:=fun b e=>paramRows 3 3 D₂ (z,(chosenRow R (X v.1) (Y v.1) b,chosenRow R (X v.2) (Y v.2) e))-
      (CubeTensorMoments.bil (g R) (upperMark 3 (X v.1) b) (upperMark 3 (X v.2) e)+
       CubeTensorMoments.bil (g R) (upperMark 3 (X v.2) e) (upperMark 3 (X v.1) b))
    change |d true true-d false true-d true false+d false false|≤_
    change ∀b e,|d b e|≤B*z*r v.1^3*r v.2^3 at F
    have f:=abs_le.mp (F true true);have g:=abs_le.mp (F false true)
    have h:=abs_le.mp (F true false);have j:=abs_le.mp (F false false)
    apply abs_le.mpr;constructor <;> linarith only [f.1,f.2,g.1,g.2,h.1,h.2,j.1,j.2]

/-- Finite-n Gaussian terms of a fitted change of rank: after the leading
constant, fourth-moment and two cubic-moment contributions have been removed,
the complete zero-, one- and two-omission remainder is of order z² (one
sixth moment), uniformly over the covariance, precision and central level. -/
theorem uniform_integrated_native_response {Ω:Type*}[MeasurableSpace Ω]{p:ℕ}{κ Λ η:ℝ}(kp:0<κ)(Lp:0<Λ)(ep:0<η)(C:ℝ)
    (q c:FisherState (p+1)→ℝ)(k:FisherState (p+1)→Tensor (p+1) 4)(g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (K:Set (Nuisance (p+1)))(hK:IsCompact K)
    (diag:∀e∈K,∀u,e.1 u u=1)(data:∀e∈K,∃A:Mat (p+1),A*A.transpose=Matrix.of e.1 ∧ (Matrix.of e.2.1)*(A*A.transpose)=1 ∧ spectrum (A*A.transpose) κ Λ)
    (lvl:∀e∈K,η<e.2.2 ∧ e.2.2<1-η)(qp:∀e∈K,0<q (e.1,e.2.2))(cap:∀e∈K,q (e.1,e.2.2)<C)
    (ge:∀e∈K,q=ᶠ[𝓝 (e.1,e.2.2)] scatterRadius (p+1))
    (qr:ContDiff ℝ 7 q)(cr:ContDiff ℝ 7 c)(kr:∀u,ContDiff ℝ 7 (fun s=>k s u))(gr:∀u v,ContDiff ℝ 7 (fun s=>g s u v)):
    ∃L:ℝ,0≤L ∧ ∀ᶠ z:ℝ in 𝓝 0,∀t∈Icc 0 z,∀e∈K,∀μ:Measure Ω,IsProbabilityMeasure μ→∀X Y:Ω→Vec (p+1),
      let R:=e.1
      let r:=fun u:Ω=>rowRadius R (X u) (Y u)
      let D:=fun j=>parentContrast j C q c k g e
      let k':Fourth (p+1):=fun S=>k (S,e.2.2)
      let g':Paired (p+1):=fun S=>g (S,e.2.2)
      Integrable (fun u=>r u^6) μ→
      abs ((D 0 (((z,0),0),0)-z*c (R,e.2.2))+
        (z*(∫u,fourthRemainder (D 1) R k' z (X u) (Y u) ∂μ)+
         t*(∫v,pairedRemainder (D 2) R g' z (X v.1) (X v.2) (Y v.1) (Y v.2) ∂μ.prod μ)))≤
         L*z^2*(1+∫u,r u^6 ∂μ):=by
  have det(e)(he:e∈K):0<Matrix.det e.2.1:=by
    obtain ⟨A,_,iv,_⟩:=data e he
    have fl:=congrArg Matrix.det iv
    simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at fl
    change Matrix.det e.2.1*(A.det*A.det)=1 at fl
    apply lt_of_not_ge;intro n
    linarith only [mul_nonpos_of_nonpos_of_nonneg n (mul_self_nonneg A.det),fl]
  obtain ⟨B₀,p₀,zero⟩:=uniform_baseline_price kp Lp ep C q c k g K hK diag data lvl qp cap ge (qr.of_le (by decide)) (cr.of_le (by decide))
    (fun i=>(kr i).of_le (by decide)) (fun i j=>(gr i j).of_le (by decide))
  obtain ⟨B₁,p₁,single⟩:=uniform_fitted_price 4 0 1 C q c k g K hK diag det qp cap (qr.of_le (by decide)) (cr.of_le (by decide))
    (fun i=>(kr i).of_le (by decide)) (fun i j=>(gr i j).of_le (by decide))
  obtain ⟨B₂,p₂,pair⟩:=uniform_fitted_price 3 3 2 C q c k g K hK diag det qp cap qr cr kr gr
  let B:=B₁+B₂
  have bp:0≤B:=add_nonneg p₁ p₂
  refine ⟨B₀+3*(4*B),by positivity,?_⟩
  filter_upwards [zero,single,pair] with z h₀ h₁ h₂
  intro t ht e he μ prob X Y R r D k' g' im
  letI:IsProbabilityMeasure μ:=prob
  obtain ⟨A,eq,iv,sp⟩:=data e he
  have dg:∀i,(A*A.transpose) i i=1:=fun i=>by rw [eq];exact diag e he i
  let ar:=fun S:Entries (p+1)=>(S,e.2.2)
  have gq:q=ᶠ[𝓝 ((A*A.transpose:Entries (p+1)),e.2.2)] scatterRadius (p+1):=by rw [eq];exact ge e he
  have cp:0<q (A*A.transpose,e.2.2):=by rw [eq];exact qp e he
  have cq:q (A*A.transpose,e.2.2)<C:=by rw [eq];exact cap e he
  have s:ContDiff ℝ 6 ar:=contDiff_id.prodMk contDiff_const
  have zv(j:ℝ)(v:PairRow (p+1)):=true_zero_coefficients j A (Matrix.of e.2.1) iv dg kp Lp ep (lvl e he).1 (lvl e he).2 sp C q (fun S=>c (ar S)) k' g'
    qr.continuous (fun i=>((kr i).of_le (by decide)).comp s) (fun i j=>((gr i j).of_le (by decide)).comp s) cp cq gq v
  have budget:=signed_remainder_integral R (D 1) (D 2) k' g' bp ht μ X Y im (by
    intro x y s t b d v
    have b₁:=h₁ e he x y s t b d;have b₂:=h₂ e he x y s t b d
    change abs (paramRows 4 0 (D 1) (z,v)-paramRows 4 0 (D 1) (0,v))≤_ at b₁
    change abs (paramRows 3 3 (D 2) (z,v)-paramRows 3 3 (D 2) (0,v))≤_ at b₂
    have r₁:0≤rowRadius e.1 x s:=zero_le_one.trans (bounded_dilated_choice e.1 x s b).1
    have r₂:0≤rowRadius e.1 y t:=zero_le_one.trans (bounded_dilated_choice e.1 y t d).1
    have a:=zv 1 v;have h:=zv 2 v;rw [eq] at a h
    have first:paramRows 4 0 (D 1) (0,v)=lin (k' R) (upperMark 4 x b):=a.1
    have both:paramRows 3 3 (D 2) (0,v)=CubeTensorMoments.bil (g' R) (upperMark 3 x b) (upperMark 3 y d)+
      CubeTensorMoments.bil (g' R) (upperMark 3 y d) (upperMark 3 x b):=h.2
    rw [first,pow_zero,mul_one] at b₁;rw [both] at b₂
    constructor
    · apply b₁.trans;gcongr;exact le_add_of_nonneg_right p₂
    · apply b₂.trans;gcongr;exact le_add_of_nonneg_left p₁)
  apply (abs_add_le ..).trans
  apply (add_le_add (h₀ e he) budget).trans
  have j:0≤∫u,r u^6 ∂μ:=integral_nonneg (fun _=>by positivity)
  change B₀*z^2+(3*(4*B))*z^2*(∫u,r u^6 ∂μ)≤_
  nlinarith only [mul_nonneg (mul_nonneg p₀ (sq_nonneg z)) j,mul_nonneg bp (sq_nonneg z)]

theorem uniform_integrated_response {p:ℕ}{κ Λ η:ℝ}(kp:0<κ)(Lp:0<Λ)(ep:0<η)(C:ℝ)
    (q c:FisherState (p+1)→ℝ)(k:FisherState (p+1)→Tensor (p+1) 4)(g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (K:Set (Nuisance (p+1)))(hK:IsCompact K)
    (diag:∀e∈K,∀u,e.1 u u=1)(data:∀e∈K,∃A:Mat (p+1),A*A.transpose=Matrix.of e.1 ∧ (Matrix.of e.2.1)*(A*A.transpose)=1 ∧ spectrum (A*A.transpose) κ Λ)
    (lvl:∀e∈K,η<e.2.2 ∧ e.2.2<1-η)(qp:∀e∈K,0<q (e.1,e.2.2))(cap:∀e∈K,q (e.1,e.2.2)<C)
    (ge:∀e∈K,q=ᶠ[𝓝 (e.1,e.2.2)] scatterRadius (p+1))
    (qr:ContDiff ℝ 7 q)(cr:ContDiff ℝ 7 c)(kr:∀u,ContDiff ℝ 7 (fun s=>k s u))(gr:∀u v,ContDiff ℝ 7 (fun s=>g s u v)):
    ∃L:ℝ,0≤L ∧ ∀ᶠ z:ℝ in 𝓝 0,∀t∈Icc 0 z,∀e∈K,∀μ:Measure (Vec (p+1)×Vec (p+1)),IsProbabilityMeasure μ→
      let R:=e.1
      let r:=fun u:Vec (p+1)×Vec (p+1)=>rowRadius R u.1 u.2
      let D:=fun j=>parentContrast j C q c k g e
      let k':Fourth (p+1):=fun S=>k (S,e.2.2)
      let g':Paired (p+1):=fun S=>g (S,e.2.2)
      Integrable (fun u=>r u^6) μ→
      abs ((D 0 (((z,0),0),0)-z*c (R,e.2.2))+
        (z*(∫u,fourthRemainder (D 1) R k' z u.1 u.2 ∂μ)+
         t*(∫v,pairedRemainder (D 2) R g' z v.1.1 v.2.1 v.1.2 v.2.2 ∂μ.prod μ)))≤
         L*z^2*(1+∫u,r u^6 ∂μ):=by
  obtain ⟨L,lp,use⟩:=uniform_integrated_native_response (Ω:=Vec (p+1)×Vec (p+1))
    kp Lp ep C q c k g K hK diag data lvl qp cap ge qr cr kr gr
  refine ⟨L,lp,?_⟩
  filter_upwards [use] with z hz
  intro t ht e he μ prob
  exact hz t ht e he μ prob Prod.fst Prod.snd

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.uniform_integrated_native_response
#print axioms SelfNormalized.CubeDensityChart.uniform_integrated_response
