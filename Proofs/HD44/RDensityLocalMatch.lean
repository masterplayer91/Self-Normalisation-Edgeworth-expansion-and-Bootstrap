import HD44.RDensityLocalMeasure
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


variable {U : Set (I → ℝ)} {f g h : (I → Bool) → (I → ℝ) → ℝ}
variable {φ : Sheet p} {z : ℝ}

/-- Sum of signed orthant integrals, normalized in spatial coordinates. -/
def mass (I : Finset (Fin p)) (t : Vec p) (f : (I → Bool) → (I → ℝ) → ℝ) :=
  ∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I t,f u x

def Match (I : Finset (Fin p)) (t : Vec p) (U : Set (I → ℝ))
    (f : (I → Bool) → (I → ℝ) → ℝ) (z B : ℝ) :=
  MeasurableSet U ∧ ∃ g h : (I → Bool) → (I → ℝ) → ℝ,
    (∀ u, IntegrableOn (g u) (Uniform.Cubic.orthant I t)) ∧
    (∀ u, IntegrableOn (h u) (Uniform.Cubic.orthant I t ∩ U)) ∧
    (∀ u, ∀ x ∈ Uniform.Cubic.orthant I t ∩ U, |f u x - g u x| ≤ h u x) ∧
    |mass I t g - z| + (∑ u,charge (Uniform.Cubic.orthant I t) U (f u) (g u) (h u)) ≤ B

theorem Match.bound (m : Match I t U f z B)
    (fi : ∀ u, IntegrableOn (f u) (Uniform.Cubic.orthant I t)) :
    |mass I t f - z| ≤ B := by
  obtain ⟨mu,g,h,gi,hi,pt,bd⟩ := m
  refine le_trans ?_ bd
  have b : |mass I t f - mass I t g| ≤
      ∑ u,charge (Uniform.Cubic.orthant I t) U (f u) (g u) (h u) := by
    rw [mass,mass,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ =>
      split_charge (Uniform.Cubic.orthant_meas ..) mu (fi u) (gi u) (hi u) (pt u))
  exact (abs_sub_le (mass I t f) (mass I t g) z).trans ((add_le_add b le_rfl).trans_eq
    (add_comm ..))

theorem fitted_match (sp : 0 < σ)
    (m : Match I (fun j => t j+r) U (fittedDensity Y l a ν I σ) z B)
    (pos : ∀ w ∈ chart Y l 51,∀ j ∈ I,0 ≤ faceThreshold Y l a t j w + r) :
    |kernelBlock (sample ν n) (fitLinear Y) (faceThreshold Y l a t) I (chart Y l 51) σ r -
      z| ≤ B := by
  rw [fitted_orthants Y l a t I sp ν r pos]
  exact m.bound (fitted_integrable Y l a ν I sp _)

/-- The two shifted orthants may use different localization sets and
different signed reference laws. -/
def Spatial (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ) (t : Vec p)
    (ν : ProbabilityMeasure ℝ) (F : Mat p) (q A T κ V : ℝ) (e : Vec p)
    (φ : Sheet p) (J : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    let b := blockExponent n p I.card T κ
    let w := blurWidth n p I.card q
    let σ := scaleB n p I.card J q
    let allowance := A^(2*I.card)*(V+∑ j ∈ I,e j) * joint (table F q) I + exp (-b)/2
    ∀ r : ℝ, r = 2*w ∨ r = -(2*w) →
      ∃ U : Set (I → ℝ), Match I (fun j => t j + r) U
        (fittedDensity Y l a ν I σ) (φ I) allowance

end HD44.Six.Counts.SparseRank.Tiles
