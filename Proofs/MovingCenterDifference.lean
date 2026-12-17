import PlainCenterIdentities
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 1250000
set_option maxRecDepth 2100

/-- Fitted-minus-raw finite Gaussian centers. This is an analytic estimate
with fixed constants before the omission level, parent and model budget.
All only-integrability hypotheses on the row jets are discharged separately
by the native leading-jet theorem. -/
theorem moving_center_price {p}(C:ℝ)(q:FisherState (p+1)→ℝ)(K:Set (Nuisance (p+1)))(hk:IsCompact K)
    (dg:∀e∈K,∀i,e.1 i i=1)(hd:∀e∈K,0<Matrix.det e.2.1)(qp:∀e∈K,0<q (e.1,e.2.2))
    (cap:∀e∈K,q (e.1,e.2.2)<C)(qr:ContDiff ℝ 7 q):
    ∃L:ℝ,0≤L ∧ ∀ᶠ z:ℝ in 𝓝 0,∀t∈Icc 0 z,∀(s:FisherState (p+1)),bareNuisance s∈K→
      q=ᶠ[𝓝 s]scatterRadius (p+1)→∀(P:RowLaw (p+1)){M:ℝ},momentBound P 6 M→∀A:Mat (p+1),
      let e:=bareNuisance s;let g:=frozenNuisance q e
      let D:=fun j:ℕ=>plainReference j C q e;let F:=fun j:ℕ=>plainReference j C Prod.snd g
      let μ:=rankCoupling P;let X:=fun x:RankDraw (p+1)=>x.1;let Y:=fun x:RankDraw (p+1)=>A.mulVec x.2
      let W:=fun u=>rowRadius s.1 (X u) (Y u)
      Integrable (fun u=>W u^6) μ→centerIntegrable D P A s.1 z→centerIntegrable D P A s.1 0→
      centerIntegrable F P A s.1 z→centerIntegrable F P A s.1 0→
      (∀b,Integrable (rankRow4 1 C q e A b) μ)→(∀b,Integrable (rankRow4 1 C Prod.snd g A b) μ)→
      (∀b d,Integrable (rankRow33 2 C q e A b d) (μ.prod μ))→(∀b d,Integrable (rankRow33 2 C Prod.snd g A b d) (μ.prod μ))→
      |finiteRankCenter D μ X Y s.1 z t-finiteRankCenter F μ X Y s.1 z t-
        finiteCorrection P (universalScalar s) (universalFourth s) (universalPair s) z t|≤
        L*z^2*(1+∫u,W u^6 ∂μ):=by
  let fr:=frozenNuisance q
  let G:=fr '' K
  have cs:Continuous fr:=continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk (qr.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  have kg:IsCompact G:=hk.image cs
  have dG:∀e∈G,∀i,e.1 i i=1:=by rintro e ⟨u,hu,rfl⟩;exact dg u hu
  have hG:∀e∈G,0<Matrix.det e.2.1:=by rintro e ⟨u,hu,rfl⟩;exact hd u hu
  have pG:∀e∈G,0<e.2.2:=by rintro e ⟨u,hu,rfl⟩;exact qp u hu
  have cG:∀e∈G,e.2.2<C:=by rintro e ⟨u,hu,rfl⟩;exact cap u hu
  obtain ⟨B,bp,bare⟩:=integrated_plain_omission C q K hk dg hd qp cap qr
  obtain ⟨H,hp,froz⟩:=integrated_plain_omission C Prod.snd G kg dG hG pG cG contDiff_snd
  obtain ⟨J,jp,base⟩:=uniform_bare_column C q K hk qr.continuous dg hd qp cap (fun _ _=>(qr.of_le (by decide)).contDiffAt)
  refine ⟨B+H+J,by positivity,?_⟩
  filter_upwards [bare,froz,base] with z ba ff bu
  intro t ht s hs sg P M mom A e g D F μ X Y W mw dz d0 fz f0 i4 j4 i3 j3
  have a:=ba t ht e hs (RankDraw (p+1)) μ X Y mw
    (by simpa only [D,Nat.cast_one,Nat.cast_ofNat,e,bareNuisance,X,Y,μ] using dz.1)
    (by simpa only [D,Nat.cast_one,Nat.cast_ofNat,e,bareNuisance,X,Y,μ] using d0.1)
    (by simpa only [D,Nat.cast_one,Nat.cast_ofNat,e,bareNuisance,X,Y,μ] using dz.2)
    (by simpa only [D,Nat.cast_one,Nat.cast_ofNat,e,bareNuisance,X,Y,μ] using d0.2)
  have ggood:g∈G:=mem_image_of_mem fr hs
  have b:=ff t ht g ggood (RankDraw (p+1)) μ X Y mw
    (by simpa only [F,Nat.cast_one,Nat.cast_ofNat,g,frozenNuisance,e,bareNuisance,X,Y,μ] using fz.1)
    (by simpa only [F,Nat.cast_one,Nat.cast_ofNat,g,frozenNuisance,e,bareNuisance,X,Y,μ] using f0.1)
    (by simpa only [F,Nat.cast_one,Nat.cast_ofNat,g,frozenNuisance,e,bareNuisance,X,Y,μ] using fz.2)
    (by simpa only [F,Nat.cast_one,Nat.cast_ofNat,g,frozenNuisance,e,bareNuisance,X,Y,μ] using f0.2)
  let md:=fun v=>fourMean (D 1) s.1 P A v;let fd:=fun v=>fourMean (F 1) s.1 P A v
  let mp:=fun v=>pairMean (D 2) s.1 P A v;let fp:=fun v=>pairMean (F 2) s.1 P A v
  let w6:=∫x,W x^6 ∂μ
  have aa:|z*(md z-md 0)+t*(mp z-mp 0)|≤B*z^2*w6:=by simpa only [md,mp,fourMean,pairMean,w6,W,D,Nat.cast_one,Nat.cast_ofNat,e,bareNuisance,X,Y,μ] using a
  have bb:|z*(fd z-fd 0)+t*(fp z-fp 0)|≤H*z^2*w6:=by simpa only [fd,fp,fourMean,pairMean,w6,W,F,Nat.cast_one,Nat.cast_ofNat,g,frozenNuisance,e,bareNuisance,X,Y,μ] using b
  have di:=dg e hs;have det:=hd e hs;have pp:=qp e hs;have cp:=cap e hs
  have s6:ContDiffAt ℝ 6 q s:=(qr.of_le (by decide)).contDiffAt
  have ea:=canonical_rank_comparison C q s di det qr.continuous ((qr.of_le (by decide)).contDiffAt) pp cp sg
  have four:md 0-fd 0=lin (universalFourth s) (moment P 4):=by
    simp only [md,fd,D,F,Nat.cast_one];change fourMean (plainReference 1 C q e) e.1 P A 0-fourMean (plainReference 1 C Prod.snd g) g.1 P A 0=_
    rw [fourMean_anchor,fourMean_anchor,←ea.2.1];exact signed_one_anchor P mom 1 C q s A di det s6 pp cp sg i4 j4
  have pair:mp 0-fp 0=2*bil (universalPair s) (moment P 3) (moment P 3):=by
    simp only [mp,fp,D,F,Nat.cast_ofNat];change pairMean (plainReference 2 C q e) e.1 P A 0-pairMean (plainReference 2 C Prod.snd g) g.1 P A 0=_
    rw [pairMean_anchor,pairMean_anchor,←ea.2.2];exact signed_two_anchor P mom 2 C q s A di det qr.continuous.measurable s6 pp cp i3 j3
  let bias:=universalScalar s
  have c:=bu e hs
  change |bareColumn C q (e,z)-bareColumn C q (e,0)-z*rankScalar C q s|≤J*z^2 at c
  rw [ea.1,←frozen_column_eq C z q e di] at c
  have rep:finiteRankCenter D μ X Y s.1 z t-finiteRankCenter F μ X Y s.1 z t-
        finiteCorrection P (universalScalar s) (universalFourth s) (universalPair s) z t=
      (bareColumn C q (e,z)-bareColumn C Prod.snd (g,z)-z*bias)+
        ((z*(md z-md 0)+t*(mp z-mp 0))-(z*(fd z-fd 0)+t*(fp z-fp 0))):=by
    have ea:finiteRankCenter D μ X Y s.1 z t=bareColumn C q (e,z)+z*md z+t*mp z:=by
      simp only [finiteRankCenter,D,Nat.cast_zero,plainReference,bareColumn,md,mp,fourMean,pairMean,μ,X,Y,e,bareNuisance]
    have eb:finiteRankCenter F μ X Y s.1 z t=bareColumn C Prod.snd (g,z)+z*fd z+t*fp z:=by
      simp only [finiteRankCenter,F,Nat.cast_zero,plainReference,bareColumn,fd,fp,fourMean,pairMean,μ,X,Y,g,frozenNuisance,e,bareNuisance]
    rw [ea,eb]
    change ((bareColumn C q (e,z)+z*md z+t*mp z)-(bareColumn C Prod.snd (g,z)+z*fd z+t*fp z)-
        (z*bias+z*lin (universalFourth s) (moment P 4)+(2*t)*bil (universalPair s) (moment P 3) (moment P 3)))=_
    rw [←four,show (2*t)*bil (universalPair s) (moment P 3) (moment P 3)=t*(mp 0-fp 0) by rw [pair];ring]
    ring
  rw [rep]
  have wn:0≤w6:=integral_nonneg (fun _=>by positivity)
  apply (abs_add_le ..).trans ((add_le_add c ((abs_sub ..).trans (add_le_add aa bb))).trans _)
  change J*z^2+(B*z^2*w6+H*z^2*w6)≤(B+H+J)*z^2*(1+w6)
  nlinarith only [mul_nonneg bp (sq_nonneg z),mul_nonneg hp (sq_nonneg z),mul_nonneg (mul_nonneg jp (sq_nonneg z)) wn]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.moving_center_price
