import FixedOuter
import PopulationResults
noncomputable section
namespace SelfNormalized.FixedRectangle
open MeasureTheory Specification Experiments RowCoefficient OperatorCylinder Finset Real PopulationAssembly CoarseSample GrowingGaussian ProjectedSandwich Filter
open scoped BigOperators Matrix Topology

/-- The positive-orthant central estimate, at a fixed dimension and the original moment order. -/
def Central (k:ℕ)(q M κ K b ρ:ℝ):Prop:=
  ∃ C:ℝ,0≤C ∧ ∀ᶠ n:ℕ in atTop,
    ∀(P:RowLaw k)(A:Matrix (Fin k) (Fin k) ℝ),standardRows P→momentBound P q M→spectralBounds P κ K→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P k b ρ→
    ∀(str:Fin k→Bool)(t:Vec k),(∀i,0≤t i ∧ t i≤fixedHeight M n)→
      |rectangleMass P n (event str t)-expansion P A (event str t) 2 n|≤C/(n:ℝ)^((q-2)/2)

private theorem eventualW (p:ℕ):∀ᶠ n:ℕ in atTop,wScale n p≤1:=by
  have lim:Tendsto (fun n:ℕ=>sqrt (n:ℝ)) atTop atTop:=by
    simp_rw [sqrt_eq_rpow];exact (tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_ge_atTop (max 1 ((ell p)^(3/2:ℝ)))] with n hn
  have hpos:0<sqrt (n:ℝ):=lt_of_lt_of_le (by norm_num: (0:ℝ)<1) ((le_max_left ..).trans hn)
  exact (div_le_one hpos).mpr ((le_max_right ..).trans hn)

theorem central_to_all (p:ℕ) {q M κ K b ρ:ℝ} (hq:3≤q)(q4:q≤4)(M0:0≤M)(kp:0<κ)(Kp:0<K)
    (central:∀k,0<k→k≤p→Central k q M κ K b ρ):
    ∃ C:ℝ,0≤C ∧ ∀ᶠ n:ℕ in atTop,∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
      standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P p b ρ→
      ∀S,isRectangle S→|rectangleMass P n S-expansion P A S 2 n|≤C/(n:ℝ)^((q-2)/2):=by
  classical
  have choices(k:Fin (p+1)):∃C:ℝ,0≤C ∧ ∀ᶠ n:ℕ in atTop,(0<k.val→
    ∀(P:RowLaw k.val)(A:Matrix (Fin k.val) (Fin k.val) ℝ),standardRows P→momentBound P q M→spectralBounds P κ K→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P k.val b ρ→
    ∀(str:Fin k.val→Bool)(t:Vec k.val),(∀i,0≤t i ∧ t i≤fixedHeight M n)→
      |rectangleMass P n (event str t)-expansion P A (event str t) 2 n|≤C/(n:ℝ)^((q-2)/2)):=by
    by_cases hk:0<k.val
    · obtain ⟨C,c,ev⟩:=central k.val hk (by omega)
      exact ⟨C,c,ev.mono (fun n h _=>h)⟩
    · exact ⟨0,le_rfl,Eventually.of_forall (fun n d=>(hk d).elim)⟩
  choose c cp vals using choices
  let h:=rareConstant 2 κ M
  let C:ℝ:=(∑j,c j)+4*p*(1+h)
  have h0:0≤h:=rareConstant_nonneg 2 κ M0
  have c0:0≤C:=add_nonneg (Finset.sum_nonneg (fun i _=>cp i)) (by positivity)
  refine ⟨5^p*C,by positivity,?_⟩
  have both:∀ᶠ n:ℕ in atTop,∀k:Fin (p+1),wScale n k.val≤1:=Filter.eventually_all.mpr (fun _=>eventualW _)
  filter_upwards [Filter.eventually_all.mpr vals,both,eventually_ge_atTop (1:ℕ)] with n stored bounded hn
  intro P A std mom spec fac gap S rs
  let d:=(n:ℝ)^((q-2)/2)
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have dn:0<d:=by dsimp [d];positivity
  have dn1:d≤n:=(rpow_le_rpow_of_exponent_le n1 (show (q-2)/2≤1 by linarith)).trans_eq (rpow_one _)
  rw [mul_div_assoc]
  apply sampling_rectangles P A kp Kp spec fac _ S rs
  intro k e sg str t signs nonneg B
  have km:k≤p:=by simpa using Fintype.card_le_of_injective _ e.injective
  let i:Fin (p+1):=⟨k,by omega⟩
  obtain ⟨F,ff,pr⟩:=existsLowerFactor P A e sg fac
  let Q:=lowerLaw P e sg
  have rt:MeasurableSet (event str t):=rectangleMeas (event_Rect str t)
  change |rectangleMass P n (selectOriented e sg ⁻¹' event str t)-expansion P A (selectOriented e sg ⁻¹' event str t) 2 n|≤C/d
  rw [rectangleMassLower P e sg signs _ rt, expansionLower P A F e sg signs pr _ rt]
  have st:=standardLower P e sg signs std
  have mo:=momentLower P e sg signs mom
  have sp:=spectralLower P e sg signs spec
  have ga:=gapLower P e sg signs gap
  by_cases kpos:0<k
  · by_cases cut:∀j,t j≤fixedHeight M n
    · have z:=stored i kpos Q F st mo sp ff (fun J j1 j2=>ga J j1 (j2.trans km)) str t (fun j=>⟨nonneg j,cut j⟩)
      exact z.trans (div_le_div_of_nonneg_right ((Finset.single_le_sum (fun a _=>cp a) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (by positivity))) dn.le)
    · push_neg at cut
      have z:=outer hn kpos Q F hq (by simpa using hq:(2+1:ℕ)≤q) M0 kp Kp st mo sp ff (bounded i) str t cut
      apply z.trans
      have rx:0≤4*(k:ℝ)*(1+h):=by positivity
      have lim:4*(k:ℝ)*(1+h)≤C:=by
        dsimp only [C];have m: (k:ℝ)≤p:=by exact_mod_cast km
        nlinarith only [Finset.sum_nonneg (s:=Finset.univ) (fun j _=>cp j),mul_le_mul_of_nonneg_right m (show 0≤1+h by linarith)]
      exact (div_le_div_of_nonneg_right lim (by positivity)).trans (div_le_div_of_nonneg_left c0 dn dn1)
  · have zero:k=0:=by omega
    subst k
    have eu:event str t=Set.univ:=by ext x;simp [event]
    rw [eu,explicitTwoTerms _ F _ n kp Kp hq mo st sp ff MeasurableSet.univ]
    letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
    letI:IsProbabilityMeasure (lowerLaw P e sg:Measure (Vec 0)) := (lowerLaw P e sg).2
    have pu:(Measure.pi (fun _:Fin n=>(lowerLaw P e sg:Measure (Vec 0)))) Set.univ=1:=by
      letI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(lowerLaw P e sg:Measure (Vec 0)))):=Measure.pi.instIsProbabilityMeasure _
      exact measure_univ
    simpa [rectangleMass,gaussianBoundary,firstCorrection,pu] using div_nonneg c0 dn.le
end SelfNormalized.FixedRectangle
