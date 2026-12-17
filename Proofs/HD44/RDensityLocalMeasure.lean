import HD44.LaplaceKernel
import HD44.LowFrequencyReduction
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ T V J q c₀ d₀ τ r : ℝ}
variable {I : Finset (Fin p)} {s θ d t e : Vec p} {F : Mat p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι] {l : Labels ι p} {a : Fin p → ι → ℝ}


/-- One fitted density for each choice of signs on the active coordinates. -/
def fittedDensity (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (σ : ℝ) (u : I → Bool) (x : I → ℝ) :=
  smoothDensity Y l a (selectSigns I u) (extendI I x) ν I σ

theorem fitted_integrable (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (sp : 0 < σ) (t : Vec p) (u : I → Bool) :
    IntegrableOn (fittedDensity Y l a ν I σ u) (Uniform.Cubic.orthant I t) := by
  rw [←integrable_indicator_iff (Uniform.Cubic.orthant_meas I t)]
  have e : (Uniform.Cubic.orthant I t).indicator (fittedDensity Y l a ν I σ u) =
      fun x => ∫ w in chart Y l 51,cutProd Y l a (selectSigns I u) t I σ w x ∂sample ν n := by
    funext x
    simp_rw [cut_at]
    by_cases hx : x ∈ Uniform.Cubic.orthant I t
    · simp only [Set.indicator_of_mem hx,fittedDensity,smoothDensity]
    · simp [hx]
  rw [e]
  exact (cut_joint Y l a (selectSigns I u) t I sp ν).integral_prod_right

/-- A spatial comparison needs control on the central set and separate
absolute masses in the tails. The reference may be a signed density. -/
def charge (O U : Set (I → ℝ)) (f g h : (I → ℝ) → ℝ) :=
  (∫ x in O ∩ U,h x) + (∫ x in O \ U,|f x|) + (∫ x in O \ U,|g x|)

theorem split_charge {O U : Set (I → ℝ)} {f g h : (I → ℝ) → ℝ}
    (mo : MeasurableSet O) (mu : MeasurableSet U)
    (fi : IntegrableOn f O) (gi : IntegrableOn g O) (hi : IntegrableOn h (O ∩ U))
    (pt : ∀ x ∈ O ∩ U, |f x-g x| ≤ h x) :
    |(∫ x in O,f x) - ∫ x in O,g x| ≤ charge O U f g h := by
  have v : |(∫ x in O ∩ U,f x) - ∫ x in O ∩ U,g x| ≤ ∫ x in O ∩ U,h x := by
    rw [←integral_sub (fi.mono_set Set.inter_subset_left) (gi.mono_set Set.inter_subset_left),
      ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hi
    filter_upwards [ae_restrict_mem (mo.inter mu)] with x hx
    rw [Real.norm_eq_abs]
    exact pt x hx
  have w : |∫ x in O \ U,f x| ≤ ∫ x in O \ U,|f x| := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ:=volume.restrict (O \ U)) f)
  have w' : |∫ x in O \ U,g x| ≤ ∫ x in O \ U,|g x| := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ:=volume.restrict (O \ U)) g)
  rw [←integral_inter_add_diff mu fi,←integral_inter_add_diff mu gi,charge]
  rw [abs_le] at v w w' ⊢
  constructor <;> linarith

end HD44.Six.Counts.SparseRank.Tiles
