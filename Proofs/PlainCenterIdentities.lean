import PlainIntegratedOmission
import RankAnchorIntegrals
import FiniteCenterIdentity
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 1250000
set_option maxRecDepth 2100

def fourMean {p}(D:PathDomain p→ℝ)(R:Entries p)(P:RowLaw p)(A:Mat p)(z:ℝ):ℝ:=
  ∫x:RankDraw p,fourthRemainder D R 0 z x.1 (A.mulVec x.2) ∂rankCoupling P
def pairMean {p}(D:PathDomain p→ℝ)(R:Entries p)(P:RowLaw p)(A:Mat p)(z:ℝ):ℝ:=
  ∫x:RankDraw p×RankDraw p,pairedRemainder D R 0 z x.1.1 x.2.1 (A.mulVec x.1.2) (A.mulVec x.2.2) ∂(rankCoupling P).prod (rankCoupling P)
theorem fourMean_anchor {p}(j C:ℝ)(q:FisherState p→ℝ)(e:Nuisance p)(P:RowLaw p)(A:Mat p):
    fourMean (plainReference j C q e) e.1 P A 0=∫x,rankSigned4 (rankRow4 j C q e A) x ∂rankCoupling P:=by
  simp only [fourMean,fourthRemainder,rankSigned4,lin,Pi.zero_apply,zero_mul,sum_const_zero,sub_zero];rfl
theorem pairMean_anchor {p}(j C:ℝ)(q:FisherState p→ℝ)(e:Nuisance p)(P:RowLaw p)(A:Mat p):
    pairMean (plainReference j C q e) e.1 P A 0=∫x,rankSigned33 (rankRow33 j C q e A) x ∂(rankCoupling P).prod (rankCoupling P):=by
  simp only [pairMean,pairedRemainder,rankSigned33,bil,Pi.zero_apply,zero_mul,sum_const_zero,sub_zero,add_zero];rfl

theorem frozen_column_eq {p}(C z:ℝ)(q:FisherState p→ℝ)(e:Nuisance p)(dg:∀i,e.1 i i=1):
    bareColumn C Prod.snd (frozenNuisance q e,z)=bareColumn C q (e,0):=by
  unfold bareColumn frozenNuisance
  dsimp only
  rw [zero_row_rank z e.1 e.2.1 dg,zero_row_rank 0 e.1 e.2.1 dg]
  have same:fittedRegion (physicalFit Prod.snd (q (e.1,e.2.2)) 0 0 0) C (bareAxes e.1 z)=
      fittedRegion (physicalFit q e.2.2 0 0 0) C (bareAxes e.1 0):=by
    ext y
    have cov:covMark (bareAxes e.1 0,y)=e.1:=by funext i l;simp [covMark,bareAxes]
    simp [fittedRegion,physicalFit,levelOffset,lin,bil,cov]
  rw [same]

end SelfNormalized.CubeDensityChart
