import SelfNormalized.Section819FixedLocal
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

theorem fixed_centered [NeZero n] {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (A:Matrix (Fin p) (Fin p) ℝ) (t:ℝ):
    Integrable (fun x:Rows n p=>fixedRank P A x t) (sample P n) ∧
    (∫x:Rows n p,fixedRank P A x t ∂sample P n)=curve A t:=by
  let g:=gramScore (priceTable n P A Finset.univ t) P
  obtain ⟨gi,ge⟩:=centered_score data (priceTable n P A Finset.univ t)
  have ii(i:Fin n):Integrable (fun x:Rows n p=>g (x i)) (sample P n):=
    ((sample_row_preserving P i).integrable_comp gi.aestronglyMeasurable).mpr gi
  have ee(i:Fin n):(∫x:Rows n p,g (x i) ∂sample P n)=0:=by
    have b:=(sample_row_preserving P i).map_eq
    rw [←show (∫ y,g y ∂(P:Measure (Vec p)))=0 from ge,←b,
        integral_map (measurable_pi_apply _).aemeasurable (by rw [b];exact gi.aestronglyMeasurable)]
  have ss:=integrable_finset_sum Finset.univ (fun i _=>ii i)
  simp_rw [fixed_rank_eq]
  change Integrable (fun x:Rows n p=>curve A t+(∑i,g (x i))/(n:ℝ)) (sample P n) ∧
    (∫x:Rows n p,curve A t+(∑i,g (x i))/(n:ℝ) ∂sample P n)=curve A t
  refine ⟨(integrable_const _).add (ss.div_const _),?_⟩
  rw [integral_add (integrable_const _) (ss.div_const _),integral_div,
    integral_finset_sum _ (fun i _=>ii i)]
  simp [ee]

end OrdinaryWildThreeHalves.EvenFit
