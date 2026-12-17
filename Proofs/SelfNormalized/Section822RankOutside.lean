import SelfNormalized.Section822RankBracket4

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



theorem rank_outside [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (ep:0<η) (eu:η<1/2)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (rp:0<r) (rb:r≤topRadius n p L)
    (ru:rate n p≤1) (x:Rows n p) (w:Vec n)
    (outside:rankCenter A r L x∉Icc (η/4) (1-η/4))
    (small:rankEnergy4 P A r κ U L η x w<η^2/128):
    1-3*η/8 < early4 P A r L x:=by
  letI:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
  have a:=Move.central_abs A ep cent
  have b:=capped_bounds (t:=OrdinaryWildThreeHalves.score x) rp rb
  have f:gaussianMaxCDF A r ≤ rankCenter A r L x:=
    measureReal_mono (fun _ h j=>(h j).trans b.2.1) (measure_ne_top _ _)
  have h:1-η/4<rankCenter A r L x:=lt_of_not_ge
    (fun e=>outside ⟨by linarith only [f,a.1,ep],e⟩)
  have lo:r≤OrdinaryWildThreeHalves.score x:=by
    by_contra! bad
    have g:cappedPoint r (topRadius n p L) (OrdinaryWildThreeHalves.score x)=r:=
      max_eq_left ((min_le_right ..).trans bad.le)
    unfold rankCenter at h;rw [g] at h
    linarith only [h,a.2,ep]
  have est:=(frozen_estimates4 data kp up ep A fac cent rp rb ru x w
    (small.le.trans (by nlinarith only [ep,eu]))).1
  have r0:1-3*η/8<baseOuter4 P A r L x:=by
    by_contra! bad
    have f₀:η/8≤rankCenter A r L x-baseOuter4 P A r L x:=by linarith only [h,bad]
    linarith only [est,small,pow_le_pow_left₀ (by positivity) f₀ 2]
  rw [early4,below,if_neg (not_lt.mpr lo)]
  exact lt_of_lt_of_le (lt_min (by linarith only [ep]:1-3*η/8<1) r0) (le_max_right ..)

def tailDecision [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (r L η:ℝ) (V:Rows n p→ℝ):Set (Rows n p):=
  {x|rankCenter A r L x∉Icc (η/4) (1-η/4) ∧ early4 P A r L x-V x≤1-η/2}

theorem rank_tail_cost (wt:weightClass ν B) (kp:0<κ) (up:0<U)
    (ep:0<η) (eu:η<1/2) (mn:0≤M) (L:ℝ) {C:ℝ} (cp:0<C):
    ∃H:ℝ,0<H ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    rate n p≤1 → ∀r:ℝ, 0<r → r≤topRadius n p L → curve A r∈Icc η (1-η) →
    ∀V:Rows n p→ℝ,Charge (sample P n) V (C*(logSize n p^3/n)) →
    (sample P n).real (tailDecision P A r L η V)≤H*(logSize n p^3/n):=by
  obtain ⟨D,dpos,entry⟩:=cube_refit_charge (κ:=κ) (U:=U) wt mn
  have rn:=rank_price_nn4 kp U L η M B D mn dpos.le
  refine ⟨rankPrice4 κ U L η M B D/(η^2/128)+C/(η/8),by positivity,?_⟩
  intro n p _ _ P A data fac ru r rp rb cent V vc
  have ec:=rank_energy_charge4 (n:=n) data wt kp up ep mn A fac cent dpos.le (entry n p P data) L
  obtain ⟨E,ce,f⟩:=conditional_cost ec
  have de:0<η^2/128:=by positivity
  have dv:0<η/8:=by positivity
  refine le_trans ?_ ((add_le_add (ce.large de) (vc.large dv)).trans_eq (by ring))
  refine le_trans (measureReal_mono ?_) (measureReal_union_le ..)
  rintro x ⟨out,low⟩
  rcases le_or_gt (η/8) (V x) with large|small
  · exact Or.inr large
  left
  refine conditional_envelope (ν:=ν) (W:=fun z=>rankEnergy4 P A r κ U L η z.1 z.2) x (ce.nn _) (f x) (by nlinarith only [ep,eu]) ?_
  intro w
  exact le_of_not_gt (fun e=>by
    have v:=rank_outside data kp up ep eu A fac cent rp rb ru x w out e
    linarith only [low,v,small])

end OrdinaryWildThreeHalves.EvenFit.One
