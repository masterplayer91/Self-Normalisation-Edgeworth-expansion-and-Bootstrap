import HD44.XTailPair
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

open Osc.Retain
open Uniform.Cubic (signDir prefactor outside outside_meas)
variable {U E N r W Z : ℝ} {u : I → Bool} {v : I → ℝ}


def UniformPaired (M κ K b ρ : ℝ) : Prop :=
  ∀ B U H : ℝ, 1 ≤ B → 3 ≤ U → 1 ≤ H → ∃ G : ℝ, 0 ≤ G ∧ ∃ τ : ℝ, 0 < τ ∧
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
  ∀ {P : RowLaw p} {F : Mat p} {q a : ℝ} {I : Finset (Fin p)},
    Laws P M κ K b ρ → Factor P F → ChartBounds P n F q a B →
    I.Nonempty → I.card ≤ order n p →
    ∀ u x v, x ∈ innerBall n I H → v ∈ innerBall n I H →
      PairedControl P n F q a U κ G I u x v ∧
      ‖probeScalar n P F q a I κ u (x,v)‖ ≤ exp (G*I.card) * eps n p^2

def RefWave (n : ℕ) (P : RowLaw p) (F : Mat p) (q a : ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) (x v : I → ℝ) :=
  gaussianWave P I κ u x v + popWave n P F q a I κ u x v

def obsInverse (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (f : Fin p → Osc.Cubic p)
    (R : ℝ) (I : Finset (Fin p)) (κ J : ℝ) (u : I → Bool) (x v : I → ℝ) :=
  Osc.Retain.inversion P (polynomials P n q a) (baseLevel P n q a) (Osc.Retain.region n f R)
    (selectSigns I u) (canonicalTilt P I (selectSigns I u) κ x) (extendI I x)
    I (scaleB n p I.card J q) v

def swap (u : I → Bool) := fun i => !(u i)

def evenInverse (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (f : Fin p → Osc.Cubic p)
    (R : ℝ) (I : Finset (Fin p)) (κ J : ℝ) (u : I → Bool) (x v : I → ℝ) :=
  (obsInverse P n q a f R I κ J u x v + obsInverse P n q a f R I κ J (swap u) x v) / 2

def evenDensity (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (f : Fin p → Osc.Cubic p)
    (R : ℝ) (I : Finset (Fin p)) (κ J c : ℝ) (u : I → Bool) (x : I → ℝ) :=
  (lowDensity P n q a f R I κ J c u x + lowDensity P n q a f R I κ J c (swap u) x) / 2

end HD44.Six.Counts.SparseRank.Pop
