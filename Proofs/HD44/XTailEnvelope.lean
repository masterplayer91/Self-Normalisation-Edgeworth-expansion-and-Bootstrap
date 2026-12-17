import HD44.XTailThreshold
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}

open Winner (dot freq)
open Tilt.Jet (Controlled massFactor massFactor_nn)
open TrialPoly (levelFloor level_pos location_lower)
variable {y s : Vec p} {h : ℝ}


open scoped Matrix
open Tiles.Gauss (weight_integrable transported law_mass)

theorem envelope_set (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (u : I → Bool) {E : Set (I → ℝ)} (me : MeasurableSet E) :
    Integrable (gaussEnvelope P I κ u) ∧
    (∫ x in E,gaussEnvelope P I κ u x) ≤
      Tiles.gaussCost^I.card * (freq p).real {z | signedMap F I (selectSigns I u) *ᵥ z ∈ E} := by
  obtain ⟨R,ru,eq,bd⟩ := base_factor kp law fac u
  let f := canonicalTilt P I (selectSigns I u) κ
  let e := fun x => ∑ j,f x j * extendI I x j
  have en := energy_factor fac ru eq e (fun x => by
    obtain ⟨ht,th,_⟩ := canonicalTilt_spec kp law I (fun i _ => select_abs I u i) x
    exact ⟨f x,ht,th,rfl⟩)
  have gi : Integrable (gaussEnvelope P I κ u) := weight_integrable ru en
  have tr : (∫ x in E,gaussEnvelope P I κ u x) =
      |R.det| * (√(2*Real.pi))^Fintype.card I *
        (freq p).real {z | signedMap F I (selectSigns I u) *ᵥ z ∈ E} := by
    rw [←law_mass R _ eq me]
    exact transported ru en me
  refine ⟨gi,?_⟩
  rw [tr,Tiles.gaussCost,mul_pow,←Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bd (by positivity)) measureReal_nonneg

def envelopePrice (C T κ : ℝ) := Tiles.gaussCost * thresholdPrice C T κ

theorem envelopePrice_pos (C T κ : ℝ) : 0 < envelopePrice C T κ :=
  mul_pos Tiles.gaussCost_pos (thresholdPrice_pos ..)

theorem envelope_orthant (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ne : I.Nonempty) (u : I → Bool)
    (hy : ∀ i ∈ I, q - C/q ≤ y i) :
    (∫ x in Uniform.Cubic.orthant I y, gaussEnvelope P I κ u x) ≤
      envelopePrice C T κ ^ I.card * joint (table F q) I := by
  have h := (envelope_set kp law fac u (Uniform.Cubic.orthant_meas I y)).2
  refine h.trans ?_
  rw [envelopePrice,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg Tiles.gaussCost_pos.le _)
  simp only [Uniform.Cubic.orthant,Set.mem_setOf_eq,projection,Subtype.forall]
  exact threshold_bound kp law fac loc ne (fun i _ => select_abs I u i) hy

theorem envelope_integrable (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (u : I → Bool) : Integrable (gaussEnvelope P I κ u) :=
  (envelope_set kp law fac u MeasurableSet.univ).1

end HD44.Six.Counts.SparseRank.Pop
