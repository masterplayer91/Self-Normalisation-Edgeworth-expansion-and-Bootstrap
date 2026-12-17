import MovingRankBaseline
import FrozenRankIdentity
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 800000
set_option maxRecDepth 1800

def bareNuisance {p}(s:FisherState p):Nuisance p:=(s.1,invEntries s.1,s.2)
def frozenNuisance {p}(q:FisherState p→ℝ)(e:Nuisance p):Nuisance p:=(e.1,e.2.1,q (e.1,e.2.2))
def rankScalar {p}(C:ℝ)(q:FisherState p→ℝ)(s:FisherState p):ℝ:=baseSlope C q (bareNuisance s)
def rankFourth {p}(q:FisherState p→ℝ)(s:FisherState p):Tensor p 4:=
  let e:=bareNuisance s
  bFourth q e-bFourth Prod.snd (frozenNuisance q e)
def rankPair {p}(q:FisherState p→ℝ)(s:FisherState p)(i j:Slots p 3):ℝ:=
  let e:=bareNuisance s
  (bDouble q e i j-bDouble Prod.snd (frozenNuisance q e) i j)/2
def rankBias {p}(C:ℝ)(q:FisherState p→ℝ)(s:FisherState p)(P:RowLaw p):ℝ:=
  rankScalar C q s+lin (rankFourth q s) (moment P 4)+bil (rankPair q s) (moment P 3) (moment P 3)

theorem rank_shape_smooth {p}(r:ℕ)(C:ℝ)(q:FisherState (p+1)→ℝ)(s:FisherState (p+1))
    (dR:(Matrix.of s.1).det≠0)(dg:∀i,s.1 i i=1)(hd:0<Matrix.det (invEntries s.1))
    (qc:Continuous q)(qr:ContDiffAt ℝ (r+6:ℕ) q s)(qp:0<q s)(cap:q s<C):
    ContDiffAt ℝ r (rankScalar C q) s ∧ (∀i,ContDiffAt ℝ r (fun u=>rankFourth q u i) s) ∧
    (∀i j,ContDiffAt ℝ r (fun u=>rankPair q u i j) s):=by
  let e:=bareNuisance s
  have bare:ContDiffAt ℝ r (bareNuisance (p:=p+1)) s:=
    contDiffAt_fst.prodMk (((inv_smooth r dR).comp s contDiffAt_fst).prodMk contDiffAt_snd)
  have fzn:ContDiffAt ℝ r (fun t=>frozenNuisance q (bareNuisance t)) s:=
    contDiffAt_fst.prodMk (((inv_smooth r dR).comp s contDiffAt_fst).prodMk (qr.of_le (by exact_mod_cast (show r≤r+6 by omega))))
  have t1:r+1≤r+6:=by omega
  have t4:r+4≤r+6:=by omega
  refine ⟨(base_slope_smooth r C q e dg hd qp cap qc (qr.of_le (by exact_mod_cast t1))).comp s bare,?_,?_⟩
  · intro i
    exact ((bFour_smooth r q e dg hd (qr.of_le (by exact_mod_cast t4)) i).comp s bare).sub ((bFour_smooth r Prod.snd (frozenNuisance q e) dg hd contDiffAt_snd i).comp s fzn)
  · intro i j
    exact (((bDouble_smooth r q e dg hd qr i j).comp s bare).sub ((bDouble_smooth r Prod.snd (frozenNuisance q e) dg hd contDiffAt_snd i j).comp s fzn)).div_const 2

/-- The fourth and paired-cubic parts of the once-prepivoted rank bias
are obtained by subtracting the fixed-radius row jets from the fitted-radius
row jets. Every pure reference and mixed reference cancels separately. -/
theorem genuine_rank_bias_parts {p}(C j:ℝ)(q:FisherState p→ℝ)(s:FisherState p)(x y:Vec p)
    (dg:∀i,s.1 i i=1)(hd:0<Matrix.det (invEntries s.1))(qr:ContDiffAt ℝ 6 q s)
    (qp:0<q s)(cap:q s<C):
    let e:=bareNuisance s
    let moving:=genuineOmission j C q e x y
    let frozen:=genuineOmission j C Prod.snd (frozenNuisance q e) x y
    rowCoefficient 4 0 moving-rowCoefficient 4 0 frozen=lin (rankFourth q s) (mark 4 x) ∧
    rowCoefficient 3 3 moving-rowCoefficient 3 3 frozen=2*bil (rankPair q s) (mark 3 x) (mark 3 y):=by
  intro e moving frozen
  obtain ⟨m4,m3⟩:=genuine_wave_terms j C q e x y dg hd qr qp cap
  obtain ⟨f4,f3⟩:=genuine_wave_terms j C Prod.snd (frozenNuisance q e) x y dg hd contDiffAt_snd qp cap
  change rowCoefficient 4 0 (genuineOmission j C q e x y)-rowCoefficient 4 0 (genuineOmission j C Prod.snd (frozenNuisance q e) x y)=_ ∧ rowCoefficient 3 3 (genuineOmission j C q e x y)-rowCoefficient 3 3 (genuineOmission j C Prod.snd (frozenNuisance q e) x y)=_
  rw [m4,f4,m3,f3]
  constructor
  · simp only [lin,rankFourth,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,e]
  · unfold bil
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply sum_congr rfl;intro i _
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply sum_congr rfl;intro k _
    unfold rankPair;dsimp only [e];ring

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.rank_shape_smooth
#print axioms SelfNormalized.CubeDensityChart.genuine_rank_bias_parts
