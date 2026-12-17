import HD44.XGEnergy
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

open Tiles.Gauss (frequency_normalization weight_integrable transported law_mass)
def baseDensity (P : RowLaw p) (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) (x : I → ℝ) :=
  gaussEnvelope P I κ u x *
    (∫ v : I → ℝ, exp (-quadratic P (signDir (selectSigns I u) (extendI I v))/2))
      / (2*Real.pi)^I.card
theorem base_set (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (u : I → Bool) {E : Set (I → ℝ)} (me : MeasurableSet E) :
    Integrable (baseDensity P I κ u) ∧
    (∫ x in E,baseDensity P I κ u x) =
      (freq p).real {z | signedMap F I (selectSigns I u) *ᵥ z ∈ E} := by
  obtain ⟨R,ru,eq,_⟩ := base_factor kp law fac u
  have norm := (frequency_normalization ru eq).2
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
  refine ⟨(gi.mul_const _).div_const _,?_⟩
  unfold baseDensity
  rw [integral_div,integral_mul_const,tr,mul_right_comm]
  simp_rw [freq_quad fac]
  rw [←Fintype.card_coe,norm,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

theorem base_density (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (u : I → Bool) (y : Vec p) :
    Integrable (baseDensity P I κ u) ∧
    (∫ x in Uniform.Cubic.orthant I y, baseDensity P I κ u x) =
      (freq p).real {z | ∀ i ∈ I, y i < selectSigns I u i * (∑ l,z l*rowsOf F l i)} := by
  obtain ⟨i,h⟩ := base_set kp law fac u (Uniform.Cubic.orthant_meas I y)
  refine ⟨i,h.trans ?_⟩
  apply congrArg (freq p).real
  ext z
  simp only [Uniform.Cubic.orthant,Set.mem_setOf_eq,projection]
  exact Subtype.forall


end HD44.Six.Counts.SparseRank.Pop
