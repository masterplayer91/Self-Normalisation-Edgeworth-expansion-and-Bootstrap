import DeletionGeometry
import RetainedProjectionComplete

noncomputable section
namespace SelfNormalized.PopulationClipping
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments PopulationAssembly RowCoefficient GrowingGaussian CutProjection ProjectionSummation RectangleSieve PhysicalAssembly CoarseSample ExitSectors FaceDeletion DeletionGeometry

open scoped BigOperators Topology

def classHeight (M:ℝ):ℝ:=(sqrt (endpointDecay M))⁻¹

theorem height_formula {p:ℕ} (hp:0<p) {M D:ℝ} (d1:1≤D):sampleHeight M p D=classHeight M*sqrt (ell p+D):=by
  have x:1≤ell p:=by unfold ell;linarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  unfold sampleHeight classHeight;rw [sqrt_div (by linarith)];ring

def TrueToRoot (z:Bool) (s:ℕ) (q M κ K bC ρ:ℝ):Prop :=
  ∃Cd:ℝ,0≤Cd ∧ ∀ᶠ D:ℝ in atTop,∀{p n:ℕ}(P:RowLaw p)(A:mat p),0<n→0<p→
  tailScale n p q+RetainedJoin.scaleA z s n p=exp (1-D)→standardRows P→momentBound P q M→spectralBounds P κ K→
  (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P 1 bC ρ→RetainedJoin.lawMode z P→
  ∀(I:Fin p→Set ℝ),(∀j,(I j).OrdConnected)→(∀j,I j⊆Set.Icc (-sampleHeight M p D) (sampleHeight M p D))→
  (exp (1-D))^4≤gaussianBoundary A (box I) 0→
  |rectangleMass P n (box I)-(rowArray n P).real {x|modifiedStatistic (D*paperX n p)⁻¹ CapFourier.root0 x∈box I}|≤
    Cd*(tailScale n p q*D^(q+1))

def RootToCap (z:Bool) (s:ℕ) (q M κ K bC ρ:ℝ):Prop :=
  ∃Cc:ℝ,0≤Cc ∧ ∀ᶠ D:ℝ in atTop,∀{p n:ℕ}(P:RowLaw p)(A:mat p),0<n→0<p→
  tailScale n p q+RetainedJoin.scaleA z s n p=exp (1-D)→standardRows P→momentBound P q M→spectralBounds P κ K→
  (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P 1 bC ρ→RetainedJoin.lawMode z P→
  ∀(I:Fin p→Set ℝ),(∀j,(I j).OrdConnected)→(∀j,I j⊆Set.Icc (-sampleHeight M p D) (sampleHeight M p D))→
  (exp (1-D))^4≤gaussianBoundary A (box I) 0→
  |(rowArray n P).real {x|modifiedStatistic (D*paperX n p)⁻¹ CapFourier.root0 x∈box I}-
    (rowArray n P).real {x|modifiedStatistic (D*paperX n p)⁻¹ (retainedCap p D) x∈box I}|≤
    Cc*(tailScale n p q+RetainedJoin.scaleA z s n p)^2

theorem model_to_root {z:Bool} {s:ℕ} {q M κ K bC ρ:ℝ} (ss:2≤s)(q3:3≤q) (zq:z=true→q≤4)
    (m0:0≤M) (Kp:0<K) (bc:0<bC) (r0:0≤ρ) (r1:ρ<1):TrueToRoot z s q M κ K bC ρ := by
  let ρ':=(ρ+1)/2
  have sep:ρ<ρ':=by dsimp [ρ'];linarith
  have up:ρ'<1:=by dsimp [ρ'];linarith
  have H0:0≤classHeight M:=by unfold classHeight;positivity
  obtain ⟨C,cn,ev⟩:=PhysicalTail.retained_population_deletion (M:=M) (J:=8*K) q3 m0 H0 bc r0 sep up (by positivity) s ss
  refine ⟨C,cn,?_⟩
  filter_upwards [ev,eventually_ge_atTop (1:ℝ)] with D result d1
  intro p n P A hn hp eps std mom sp fac gap mode I ord ib ret
  obtain ⟨sg,str,kp,t,ht,me,rep,stable,total⟩:=retained_faces P A hp Kp std sp fac ord (sqrt_nonneg _) ib ret
  have el:1≤ell p:=by unfold ell;linarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  have bp:0≤tailScale n p q:=by unfold tailScale;positivity
  have a0:=RetainedJoin.a_nonneg (z:=z) (s:=s) (show 0≤wScale n p by dsimp [wScale];positivity)
  have tail:tailScale n p q≤exp (1-D):=eps ▸ le_add_of_nonneg_right a0
  have cubic:z=false→(wScale n p)^s≤exp (1-D):=by intro h;subst z;exact eps ▸ le_add_of_nonneg_left bp
  have widths(i):(0≤t i ∧ t i≤classHeight M*sqrt (ell p+D)):=by rw [←height_formula hp d1];exact ht i
  cases n with
  | zero=>omega
  | succ m=>
    exact result P z hp mom std gap (fun zz=>⟨zq zz,mode zz⟩) tail cubic I
      (fun i=>pred (str i) (kp i) (t i)) Prod.fst sg t widths me rep stable total

/-- The exact and capped stages are ordinary triangle inequalities for the very same sample and rectangles. -/
theorem deletion (z:Bool) (s:ℕ) (q M κ K bC ρ:ℝ) (a:TrueToRoot z s q M κ K bC ρ)
    (c:RootToCap z s q M κ K bC ρ):deletionForCap z s q M κ K bC ρ := by
  obtain ⟨Ca,an,as⟩:=a;obtain ⟨Cc,cn,cs⟩:=c
  refine ⟨Ca+Cc,add_nonneg an cn,?_⟩
  filter_upwards [as,cs,eventually_ge_atTop (1:ℝ)] with D ha hc d1
  intro n p P A hn hp eps std mom sp fac gap mode I ord ib ret
  have x:=ha P A hn hp eps std mom sp fac gap mode I ord ib ret
  have y:=hc P A hn hp eps std mom sp fac gap mode I ord ib ret
  have d0:0≤D:=by linarith
  have ellp:0<ell p:=by unfold ell;linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have b:0≤tailScale n p q:=by dsimp [tailScale];positivity
  have bn:0≤tailScale n p q*D^(q+1):=by positivity
  have rt:0≤(tailScale n p q+RetainedJoin.scaleA z s n p)^2:=sq_nonneg _
  exact (abs_sub_le _ ((rowArray n P).real {x|modifiedStatistic (D*paperX n p)⁻¹ CapFourier.root0 x∈box I}) _).trans
    (by nlinarith only [x,y,mul_nonneg cn bn,mul_nonneg an rt])

theorem all_but_curvature {z:Bool} {s:ℕ} {q M κ K bC ρ:ℝ} (ss:2≤s)(q3:3≤q)(zq:z=true→q≤4)
    (m0:0≤M)(kp:0<κ)(Kp:0<K)(bc:0<bC)(r0:0≤ρ)(r1:ρ<1)
    (cap:RootToCap z s q M κ K bC ρ):RetainedJoin.Sampling z s q M κ K bC ρ :=
  samplingOfDeletion ss q3 zq m0 kp Kp bc r0 r1
    (deletion z s q M κ K bC ρ (model_to_root ss q3 zq m0 Kp bc r0 r1) cap)
end SelfNormalized.PopulationClipping
