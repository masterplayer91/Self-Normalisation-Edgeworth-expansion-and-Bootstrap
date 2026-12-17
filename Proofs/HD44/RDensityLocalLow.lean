import HD44.RDensityLocalMatch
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

/-- Low-frequency inputs in physical space. Pointwise choices of the tilt
need no measurability and have no coordinatewise sign restriction. -/
def LowMatch (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (σ : ℝ) (t : Vec p) (U : Set (I → ℝ)) (z B L G c₀ : ℝ) :=
  MeasurableSet U ∧ ∃ g h : (I → Bool) → (I → ℝ) → ℝ,
    (∀ u, IntegrableOn (g u) (Uniform.Cubic.orthant I t)) ∧
    (∀ u, IntegrableOn (h u) (Uniform.Cubic.orthant I t ∩ U)) ∧
    (∀ u, ∀ x ∈ Uniform.Cubic.orthant I t ∩ U, ∃ θ : Vec p, On θ I ∧
      ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) ∧ 0 ≤ ∑ j,θ j*extendI I x j ∧
      exp (-G*((I.card:ℝ)*Dsize n p)) +
        ‖lowDensity Y l a (selectSigns I u) θ (extendI I x) ν I σ c₀ - (g u x : ℂ)‖ ≤ h u x) ∧
    |mass I t g - z| + (∑ u,charge (Uniform.Cubic.orthant I t) U
      (fittedDensity Y l a ν I σ u) (g u) (h u)) ≤ B

theorem LowMatch.toMatch (loc : LowMatch Y l a ν I σ t U z B L G c₀)
    (err : ∀ (s θ x : Vec p), (∀ j, |s j| = 1) → On θ I →
      ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → 0 ≤ ∑ j,θ j*x j →
      ‖(smoothDensity Y l a s x ν I σ : ℂ) - lowDensity Y l a s θ x ν I σ c₀‖ ≤
        exp (-G*((I.card:ℝ)*Dsize n p))) :
    Match I t U (fittedDensity Y l a ν I σ) z B := by
  obtain ⟨me,g,h,gi,hi,pt,bd⟩ := loc
  refine ⟨me,g,h,gi,hi,?_,bd⟩
  intro u x hx
  obtain ⟨θ,hθ,ht,tx,he⟩ := pt u x hx
  have high := err _ θ (extendI I x) (select_abs I u) hθ ht tx
  rw [fittedDensity,←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add high le_rfl).trans he)

def SpatialLow (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ) (t : Vec p)
    (ν : ProbabilityMeasure ℝ) (F : Mat p) (q A T κ V : ℝ) (e : Vec p)
    (φ : Sheet p) (J L G c₀ : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    let b := blockExponent n p I.card T κ
    let w := blurWidth n p I.card q
    let σ := scaleB n p I.card J q
    let allowance := A^(2*I.card)*(V+∑ j ∈ I,e j) * joint (table F q) I + exp (-b)/2
    ∀ r : ℝ, r = 2*w ∨ r = -(2*w) →
      ∃ U : Set (I → ℝ), LowMatch Y l a ν I σ (fun j => t j + r) U
        (φ I) allowance L G c₀

end HD44.Six.Counts.SparseRank.Tiles
