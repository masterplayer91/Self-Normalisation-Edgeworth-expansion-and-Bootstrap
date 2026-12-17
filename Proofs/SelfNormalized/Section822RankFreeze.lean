import SelfNormalized.Section822RankInterpolation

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



variable {M₆ K δ:ℝ}
def frozenGap [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (r L:ℝ) (x:Rows n p) (w:Vec n):=
  anchorGap P A (cappedPoint r (topRadius n p L) (OrdinaryWildThreeHalves.score x))
    (cappedPoint r (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w))) x w

def rankCenter [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ) (r L:ℝ) (x:Rows n p):=
  gaussianMaxCDF A (cappedPoint r (topRadius n p L) (OrdinaryWildThreeHalves.score x))

theorem freeze_response [NeZero n] [NeZero p]
    (data:dataClass6 P M κ U M₆) (kp:0<κ) (up:0<U) (ep:0<η) (dp:0<δ) (du:δ<1/2)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (tu:|t|≤L*√(logSize n p)) (rt:r≤t)
    (qu:|q|≤L*√(logSize n p)) (rq:r≤q) (ru:rate n p≤1) (kn:0≤K)
    (inv:|gaussianMaxCDF A q-gaussianMaxCDF A t|≤δ/2 →
      |q-t|≤K*|gaussianMaxCDF A q-gaussianMaxCDF A t|) (x:Rows n p) (w:Vec n):
    |affineRank n P A q (gramDiff P x+gramNoise id x w)-affineRank n P A t (gramDiff P x)-
      anchorGap P A t q x w| ≤
      |anchorGap P A t q x w|/2 + signCost K δ * rankEnergy P A r κ U L η M₆ x w:=by
  let X:=gramDiff P x+gramNoise id x w
  have rn:=radius_nonneg A ep cent
  have loc:|gaussianMaxCDF A q-gaussianMaxCDF A t|≤δ/2 →
      |gramResponse n P A q X-gramResponse n P A t X|≤
        K*rankWidth n A r κ U L X*|gaussianMaxCDF A q-gaussianMaxCDF A t|:=by
    intro sm
    refine (rankWidth_bound data.1 kp up A fac X rn rt rq tu qu).trans ?_
    rw [mul_right_comm K]
    exact mul_le_mul_of_nonneg_right (inv sm) (rankWidth_nn A r kp U L X)
  have a:=interpolate_rank dp du kn (rankWidth_nn (n:=n) A r kp U L X)
    (pair_energy data.1 kp up ep A fac cent tu rt qu rq x w)
    (pair_energy data.1 kp up ep A fac cent tu rt tu rt x w)
    (population_distance data kp up ep A fac cent tu rt ru)
    (population_distance data kp up ep A fac cent qu rq ru) loc
  have e:gramResponse n P A t X-gramResponse n P A t (gramDiff P x)=
      gramResponse n P A t (gramNoise id x w):=by unfold X;rw [map_add,add_sub_cancel_left]
  change gramResponse n P A t (gramDiff P x+gramNoise id x w)-_=_ at e
  rw [e] at a
  exact a

theorem freeze_gap [NeZero n] [NeZero p]
    (data:dataClass6 P M κ U M₆) (kp:0<κ) (up:0<U) (ep:0<η) (dp:0<δ) (du:δ<1/2)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (rp:0<r) (rb:r≤topRadius n p L)
    (ru:rate n p≤1) (kn:0≤K)
    (inv:∀{t q:ℝ}, gaussianMaxCDF A t∈Icc δ (1-δ) →
      |gaussianMaxCDF A q-gaussianMaxCDF A t|≤δ/2 →
      |q-t|≤K*|gaussianMaxCDF A q-gaussianMaxCDF A t|)
    (x:Rows n p) (w:Vec n) (mid:rankCenter A r L x∈Icc δ (1-δ)):
    |adaptiveGap P A r L x w-frozenGap P A r L x w| ≤
      |frozenGap P A r L x w|/2 + signCost K δ * rankEnergy P A r κ U L η M₆ x w:=by
  have a:=capped_bounds (t:=OrdinaryWildThreeHalves.score x) rp rb
  have b:=capped_bounds (t:=OrdinaryWildThreeHalves.score (resample x w)) rp rb
  exact freeze_response data kp up ep dp du A fac cent a.2.2 a.2.1 b.2.2 b.2.1 ru kn
    (inv mid) x w

end OrdinaryWildThreeHalves.EvenFit.One
