import HD44.WShiftShell
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Wild45 (W₁ W₂)
open TrialPoly
open Uniform.Cubic (On extendI len signDir selectSigns select_abs outside outside_meas orthant orthant_meas)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L K H B A κ T J q t η a D δ b ρ g R c₀ h : ℝ}
variable {F : Mat p} {ν : ProbabilityMeasure ℝ} {I : Finset (Fin p)}
variable {s θ z y : Vec p} {u : I → Bool} {x : I → ℝ}


theorem shifted_region {x : I → ℝ} (hn : 0 ≤ h) (zy : ∀ i ∈ I, |z i - y i| ≤ h)
    (diff : (x ∈ Uniform.Cubic.orthant I z ∧ x ∉ Uniform.Cubic.orthant I y) ∨
      (x ∈ Uniform.Cubic.orthant I y ∧ x ∉ Uniform.Cubic.orthant I z)) :
    x ∈ strip I y h := by
  rcases diff with ⟨xz,ny⟩ | ⟨xy,nz⟩
  · constructor
    · intro i
      exact lt_of_le_of_lt (by linarith only [(abs_le.mp (zy i i.property)).1] : y i-h ≤ z i) (xz i)
    · intro hi
      exact ny (fun i => lt_of_le_of_lt (le_add_of_nonneg_right hn) (hi i))
  · constructor
    · exact fun i => lt_of_le_of_lt (sub_le_self _ hn) (xy i)
    · intro hi
      apply nz
      intro i
      exact lt_of_le_of_lt (by linarith only [(abs_le.mp (zy i i.property)).2] : z i ≤ y i+h) (hi i)

/-- Compare two integrals on the same spatial ball by charging only the
Gaussian mass in the strip in which membership can change. -/
theorem compare_shift {f g : (I → ℝ) → ℝ} {U : Set (I → ℝ)}
    (fi : IntegrableOn f U) (gi : Integrable g) (um : MeasurableSet U)
    (gn : ∀ x,0 ≤ g x) (hn : 0 ≤ h) (zy : ∀ i ∈ I, |z i - y i| ≤ h)
    (cn : 0 ≤ C) (bd : ∀ x ∈ U, |f x| ≤ C*g x) :
    |(∫ x in Uniform.Cubic.orthant I z ∩ U, f x) -
      ∫ x in Uniform.Cubic.orthant I y ∩ U, f x| ≤ C * ∫ x in strip I y h,g x := by
  let A := Uniform.Cubic.orthant I z ∩ U
  let B := Uniform.Cubic.orthant I y ∩ U
  have am : MeasurableSet A := (Uniform.Cubic.orthant_meas ..).inter um
  have bm : MeasurableSet B := (Uniform.Cubic.orthant_meas ..).inter um
  have ai : IntegrableOn f A := fi.mono_set Set.inter_subset_right
  have bi : IntegrableOn f B := fi.mono_set Set.inter_subset_right
  have sm := strip_meas I y h
  have si := (gi.indicator sm).const_mul C
  rw [← integral_indicator am,←integral_indicator bm,
    ←integral_sub (ai.integrable_indicator am) (bi.integrable_indicator bm),
    ←integral_indicator sm,←integral_const_mul,←Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le si (ae_of_all _ fun x => ?_)
  change ‖A.indicator f x - B.indicator f x‖ ≤ C * (strip I y h).indicator g x
  have pos := mul_nonneg cn (Set.indicator_nonneg (fun x _ => gn x) x :
      0 ≤ (strip I y h).indicator g x)
  by_cases xa : x ∈ A
  · by_cases xb : x ∈ B
    · rw [Set.indicator_of_mem xa,Set.indicator_of_mem xb,sub_self,norm_zero];exact pos
    · have hit := shifted_region hn zy (x:=x) (Or.inl ⟨xa.1,fun b => xb ⟨b,xa.2⟩⟩)
      rw [Set.indicator_of_mem xa,Set.indicator_of_not_mem xb,sub_zero,Real.norm_eq_abs,
        Set.indicator_of_mem hit]
      exact bd x xa.2
  · by_cases xb : x ∈ B
    · have hit := shifted_region hn zy (x:=x) (Or.inr ⟨xb.1,fun a => xa ⟨a,xb.2⟩⟩)
      rw [Set.indicator_of_not_mem xa,Set.indicator_of_mem xb,zero_sub,norm_neg,Real.norm_eq_abs,
        Set.indicator_of_mem hit]
      exact bd x xb.2
    · rw [Set.indicator_of_not_mem xa,Set.indicator_of_not_mem xb,sub_self,norm_zero];exact pos

end HD44.Six.Counts.SparseRank.Tiles
