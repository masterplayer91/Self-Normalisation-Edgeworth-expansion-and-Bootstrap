import HD44.XTail
import HD44.XGDef
import HD44.VTarget
import HD44.WPoint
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
open Osc.Retain
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}


def lowDensity (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (f : Fin p → Osc.Cubic p)
    (R : ℝ) (I : Finset (Fin p)) (κ J c : ℝ) (u : I → Bool) (x : I → ℝ) :=
  (lowPart P (polynomials P n q a) (baseLevel P n q a) (Osc.Retain.region n f R)
    (selectSigns I u) (canonicalTilt P I (selectSigns I u) κ x) (extendI I x)
    I (scaleB n p I.card J q) c).re

def lowMass (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (f : Fin p → Osc.Cubic p)
    (R : ℝ) (I : Finset (Fin p)) (κ J c H : ℝ) (t : Vec p) :=
  ∑ u, ∫ x in Uniform.Cubic.orthant I t ∩ innerBall n I H,
    lowDensity P n q a f R I κ J c u x

def ObservedMassBounds (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∀ A : ℝ, 1 ≤ A → ∀ᶠ H : ℝ in atTop, ∃ c L G : ℝ, 0 < c ∧ spatialScale κ H ≤ L ∧ frequencyBill H T κ ≤ G ∧
    ∀ J : ℝ, 1 ≤ J → ∀ R : ℝ, 0 ≤ R →
    ∃ᶠ B in atTop, ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ f : Fin p → Osc.Cubic p,
          ObservedReady P n q a A R T κ J c L G f →
          ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
          ∀ r : ℝ, r = 2*blurWidth n p I.card q ∨ r = -(2*blurWidth n p I.card q) →
          |lowMass P n q a f R I κ J c H (fun j => baseLevel P n q a j + r) -
            popApprox P n F q a I| ≤
            B^(2*I.card) * goalRate n p * joint (table F q) I +
            exp (-blockExponent n p I.card T κ)/4

end HD44.Six.Counts.SparseRank.Pop
