import SelfNormalized.Section822Noise
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)
variable {Y:ℝ}
variable {Ω:Type*} [MeasurableSpace Ω]

theorem blur_eq (μ:Measure Ω) [IsProbabilityMeasure μ]
    {G:Set Ω} (gm:MeasurableSet G) {X:Ω→Vec k} (xm:Measurable X)
    {v:ℝ≥0} (vp:v≠0) (q:Vec k) :
    (∫y in orthant q,smDens μ (G.indicator fun _=>1) X v y) = blurred μ G X v q := by
  let N:=jitterLaw k 1
  letI:IsProbabilityMeasure N:=inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun _:Fin k=>gaussianReal 0 1))
  have am:=orthant_measurable q
  have e:MeasurableSet ((G ×ˢ Set.univ) ∩ perturbed X v (orthant q)):=
    (gm.prod MeasurableSet.univ).inter
      (((xm.comp measurable_fst).add (measurable_snd.const_smul (√(v:ℝ)))) am)
  rw [smooth_set_eq _ _ (measurable_const.indicator gm) ((integrable_const _).indicator gm)
    _ xm vp am]
  unfold blurred Measure.real
  rw [Measure.prod_apply e,←integral_toReal (measurable_measure_prodMk_left
    (ν:=N) e).aemeasurable (Eventually.of_forall fun _=>measure_lt_top _ _)]
  refine integral_congr_ae (ae_of_all _ fun x=>?_ )
  dsimp only
  by_cases l:x∈G
  · have ep:Prod.mk x ⁻¹' ((G ×ˢ Set.univ) ∩ perturbed X v (orthant q)) =
        {y|X x+√(v:ℝ) • y ∈ orthant q}:=by ext y;simp [l,perturbed]
    rw [Set.indicator_of_mem l,one_mul,ep];rfl
  · have ep:Prod.mk x ⁻¹' ((G ×ˢ Set.univ) ∩ perturbed X v (orthant q)) =
        ∅:=by ext y;simp [l]
    rw [Set.indicator_of_not_mem l,zero_mul,ep,measure_empty,ENNReal.toReal_zero]

def retainedSet (n:ℕ) (J:Fin k→Fin p) (h:Vec p→ℝ) (H T:ℝ) :=
  {z:ℝ × Rows n p|z.2 ∈ retainAll n J h H T}

theorem retained_eq (P:ProbabilityMeasure (Vec p)) (n:ℕ) (J:Fin k↪Fin p)
    (hm:Measurable h) (s H T:ℝ) {v:ℝ≥0} (vp:v≠0) (q:Vec k) :
    retainedOrthant n P J h H T s v q =
      blurred (draw P n) (retainedSet n J h H T) (trial J s (motion h)) v q := by
  have gm:MeasurableSet (retainedSet n J h H T):=measurable_snd (retain_meas n J hm H T)
  rw [←blur_eq _ gm (trial_meas J s (motion_meas n hm)) vp,retainedOrthant]
  congr 1;funext y
  simp only [smDens,draw,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
  rw [←integral_const_mul]
  apply integral_congr_ae;filter_upwards with z
  by_cases e:z∈retainedSet n J h H T
  · rw [share,Set.indicator_of_mem (show z.2∈retainAll n J h H T from e),
      Set.indicator_of_mem e]
    ring
  · rw [share,Set.indicator_of_not_mem (show z.2∉retainAll n J h H T from e),
      Set.indicator_of_not_mem e]
    ring

end OrdinaryWildThreeHalves.EvenFit.Signed
