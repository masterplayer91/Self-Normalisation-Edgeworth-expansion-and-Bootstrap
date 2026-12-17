import SelfNormalized.Section822RankEnergy4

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




open Trilinear (weightedBase centeredCDF)
variable {K δ:ℝ}
def anchorGap4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t q:ℝ) (x:Rows n p) (w:Vec n):=
  weightedBase P A x w q - randomBase P A x t + gramResponse n P A t (gramNoise id x w)

def frozenGap4 [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (r L:ℝ) (x:Rows n p) (w:Vec n):=
  anchorGap4 P A (cappedPoint r (topRadius n p L) (OrdinaryWildThreeHalves.score x))
    (cappedPoint r (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w))) x w

theorem freeze_response4 [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (ep:0<η) (dp:0<δ) (du:δ<1/2)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (tu:|t|≤L*√(logSize n p)) (rt:r≤t)
    (qu:|q|≤L*√(logSize n p)) (rq:r≤q) (ru:rate n p≤1) (kn:0≤K)
    (inv:|gaussianMaxCDF A q-gaussianMaxCDF A t|≤δ/2 →
      |q-t|≤K*|gaussianMaxCDF A q-gaussianMaxCDF A t|) (x:Rows n p) (w:Vec n)
    (small:rankEnergy4 P A r κ U L η x w≤1):
    |centeredCDF P A x w q-fullCDF P A x t-
      anchorGap4 P A t q x w| ≤
      |anchorGap4 P A t q x w|/2 + signCost K δ * rankEnergy4 P A r κ U L η x w:=by
  let X:=gramDiff P x+gramNoise id x w
  have rn:=radius_nonneg A ep cent
  have loc:|gaussianMaxCDF A q-gaussianMaxCDF A t|≤δ/2 →
      |gramResponse n P A q X-gramResponse n P A t X|≤
        K*rankWidth n A r κ U L X*|gaussianMaxCDF A q-gaussianMaxCDF A t|:=by
    intro sm
    refine (rankWidth_bound data kp up A fac X rn rt rq tu qu).trans ?_
    rw [mul_right_comm K]
    exact mul_le_mul_of_nonneg_right (inv sm) (rankWidth_nn A r kp U L X)
  have b:=cube_energy_bound data kp up ep A fac cent tu rt qu rq ru x w
    (small_cube data kp up ep A fac cent tu rt x w small)
  have a:=interpolate_rank dp du kn (rankWidth_nn (n:=n) A r kp U L X)
    (pair_energy data kp up ep A fac cent tu rt qu rq x w)
    (pair_energy data kp up ep A fac cent tu rt tu rt x w)
    b.1 b.2 loc
  have e:gramResponse n P A t X-gramResponse n P A t (gramDiff P x)=
      gramResponse n P A t (gramNoise id x w):=by unfold X;rw [map_add,add_sub_cancel_left]
  change gramResponse n P A t (gramDiff P x+gramNoise id x w)-_=_ at e
  rw [e] at a
  rw [full_split]
  exact a

theorem freeze_gap4 [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (ep:0<η) (dp:0<δ) (du:δ<1/2)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (rp:0<r) (rb:r≤topRadius n p L)
    (ru:rate n p≤1) (kn:0≤K)
    (inv:∀{t q:ℝ}, gaussianMaxCDF A t∈Icc δ (1-δ) →
      |gaussianMaxCDF A q-gaussianMaxCDF A t|≤δ/2 →
      |q-t|≤K*|gaussianMaxCDF A q-gaussianMaxCDF A t|)
    (x:Rows n p) (w:Vec n) (mid:rankCenter A r L x∈Icc δ (1-δ))
    (small:rankEnergy4 P A r κ U L η x w≤1):
    |adaptiveGap_centered P A r L x w-frozenGap4 P A r L x w| ≤
      |frozenGap4 P A r L x w|/2 + signCost K δ * rankEnergy4 P A r κ U L η x w:=by
  have a:=capped_bounds (t:=OrdinaryWildThreeHalves.score x) rp rb
  have b:=capped_bounds (t:=OrdinaryWildThreeHalves.score (resample x w)) rp rb
  exact freeze_response4 data kp up ep dp du A fac cent a.2.2 a.2.1 b.2.2 b.2.1 ru kn
    (inv mid) x w small
theorem frozen_estimates4 [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (rp:0<r) (rb:r≤topRadius n p L)
    (ru:rate n p≤1) (x:Rows n p) (w:Vec n)
    (small:rankEnergy4 P A r κ U L η x w≤1):
    (baseOuter4 P A r L x-rankCenter A r L x)^2≤2*rankEnergy4 P A r κ U L η x w ∧
    |frozenGap4 P A r L x w|≤2+8*rankEnergy4 P A r κ U L η x w:=by
  letI:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
  let t:=cappedPoint r (topRadius n p L) (OrdinaryWildThreeHalves.score x)
  have a:=capped_bounds (t:=OrdinaryWildThreeHalves.score x) rp rb
  have b:=capped_bounds (t:=OrdinaryWildThreeHalves.score (resample x w)) rp rb
  have d:=cube_energy_bound data kp up ep A fac cent a.2.2 a.2.1 b.2.2 b.2.1 ru x w
    (small_cube data kp up ep A fac cent a.2.2 a.2.1 x w small)
  have f:=center_estimates (pair_energy data kp up ep A fac cent a.2.2 a.2.1 a.2.2 a.2.1 x w)
    d.1 d.2
    measureReal_nonneg measureReal_le_one measureReal_nonneg measureReal_le_one
    (sq_nonneg (rankWidth n A r κ U L (gramDiff P x+gramNoise id x w)))
  rw [map_add (gramResponse n P A t),add_sub_cancel_left] at f
  rw [baseOuter4,full_split]
  exact f


end OrdinaryWildThreeHalves.EvenFit.One
