import SelfNormalized.Section837Population
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}
open OrdinaryWildThreeHalves.AdaptiveSieve
open EvenFit (fitStd fitFactor fitDual)
open EvenFit.One (fullCDF gramResponse)
open EvenFit.One.Trilinear (cubicResponse centeredCDF)
open EvenFit.One.Refit
open WildOrthantGeometry (orthant)
variable {s β : ℝ}
open EvenFit (Table outer affinePartial affineLayer)
open EvenFit.One.Trilinear (Cubic cubicLayer tensor monomial)
open scoped BigOperators
open EvenFit.One (fullTerm)
open EvenFit.One.Trilinear (weightedLayer weightedBase weightedMoment base_rows)
open EvenFit (gramDiff pop)
open WildCountSupport.PopulationAssembly (standardArray)

theorem mean_correction (law : dataClass P M κ K)
    (hl : 0 < l) (size : mass (linearArray n P F s β) ≤ √l) :
    let W := fittedWeights n P F s β l hl size
    let m₀ := ∫ v,lead (√(l/(n:ℝ))) W.forms.quad W.forms.cube W.lin v
      ∂(P : Measure (Fin p → ℝ))
    responseScale n P F s l*l*m₀ =
      gramResponse n P F s (pop id P) +
        (∫ v,popShift n P F s β v ∂(P : Measure (Fin p → ℝ))) / √(n:ℝ) := by
  intro W m₀
  have i := dyad_integrable law (gramResponse n P F s)
  have j := cubic_integrable law (popShift_cubic (P:=P) (n:=n) (F:=F) (s:=s) (β:=β))
  unfold m₀ W
  rw [← integral_const_mul]
  simp_rw [scaled_lead hl size]
  rw [integral_add i (j.div_const _),integral_div,gram_expectation law]

/-- The equality of the two scores in the calibration reduction. -/
theorem calibrated_score [NeZero p] (law : dataClass P M κ K)
    (hl : 0 < l) {f a : ℝ} (size : mass (linearArray n P F s f⁻¹) ≤ √l)
    (root : calibrationLevel n P F s f⁻¹ = a)
    (x : Rows n p) (ν : ProbabilityMeasure ℝ) :
    let W := fittedWeights n P F s f⁻¹ l hl size
    let d := √(l/(n:ℝ))
    let m₀ := ∫ v,lead d W.forms.quad W.forms.cube W.lin v ∂(P : Measure (Fin p → ℝ))
    let g := (responseScale n P F s l*l)/f
    maximum .upper x + g*(empirical (W.forms.fitted W.lin (fourth ν) d (vectorMean x)) x - m₀) =
      maximum .upper x +
       (gaussianMaxCDF F s + gCorrection P F x s + tCorrection P F x s f⁻¹ ν - a)/f := by
  intro W d m₀ g
  have h := mean_correction law hl size
  have b := correction_identity hl size x ν
  rw [add_assoc (gaussianMaxCDF _ _),b,← root,calibrationLevel]
  unfold g m₀ W d
  rw [div_mul_eq_mul_div,mul_sub,h]
  ring

#print axioms calibrated_score
end OrdinaryWildThreeHalves.Calibration.Endpoints
