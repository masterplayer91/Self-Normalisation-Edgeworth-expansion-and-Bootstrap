import HD44.WXMassCompare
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
open Uniform.Cubic (On extendI len signDir selectSigns select_abs prefactor)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L K H B A κ T J q t η a D δ b ρ g R c₀ h : ℝ}
variable {F : Mat p} {ν : ProbabilityMeasure ℝ} {I : Finset (Fin p)}
variable {W : Weights p B} {s θ z y : Vec p} {u : I → Bool} {x : I → ℝ}


/-- Reconstruction error for a joint spatial and frequency symbol. The
pointwise bound is integrated first in frequency, then in space, with
the signed Gaussian minor retained throughout. -/
theorem symbol_reconstruction
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pa : padded η t) (des : Mill.design P M Y) (ne : I.Nonempty)
    (io : I.card ≤ order n p) (hv : ν = W₁ ∨ ν = W₂)
    (hn : 0 ≤ H) (cn : 0 ≤ C) (gp : 0 < g)
    (jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (jm : ∀ u, Measurable (Function.uncurry (jet u)))
    (bd : ∀ u, ∀ x ∈ innerBall n I R, ∀ v ∈ innerBall n I H,
      let s := selectSigns I u
      let θ := canonicalTilt Y I s κ x
      ‖prefactor I θ (extendI I x) 0 v * coreTaylor Y q t s θ ν I v - jet u x v‖ ≤
        C^I.card * colSum Y W I * gaussEnvelope Y I κ u x * exp (-g*len I v^2)) :
    |evenCoreMass Y q t ν I κ 0 R H (boundAt (trim Y) q t) -
      symbolMass n I (boundAt (trim Y) q t) R H jet| ≤
      (symbolCost η M T κ C g)^I.card * colSum Y W I * joint (table F q) I := by
  rw [evenCoreMass,symbolMass,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ =>
    Symbol.orthant_compare (u:=u) mn ep kp ku law fac loc lo rs pa des ne io hv hn cn gp
      (jm u) (bd u)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  push_cast
  rw [symbolCost,mul_pow]
  ring

end HD44.Six.Counts.SparseRank.Tiles
