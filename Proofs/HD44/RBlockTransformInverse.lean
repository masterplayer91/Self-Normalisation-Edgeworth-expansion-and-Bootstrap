import HD44.RBlockTransformFactor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

open scoped ContDiff Matrix
open Winner (dot freq V spatial)

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

variable {x₀ : Arr p} {r : ℝ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

open Tilt.Jet (Controlled)


namespace Resolvent

/-- The inverse covariance applied to a fixed test vector. -/
def precision (a : Pair n) (z : Vec n) : Vec n :=
  (backward a)ᵀ *ᵥ (backward a *ᵥ z)

theorem precision_smooth (z : Vec n) :
    ContDiff ℝ ∞ (fun a : Pair n => precision a z) := by
  have c (i j : Fin n) : ContDiff ℝ ∞ (fun a : Pair n => backward a i j) := by
    have h : ContDiff ℝ ∞ (fun a : Pair n => (a.2-a.1) (i,j)) :=
      (contDiff_apply ℝ ℝ (i,j)).comp (contDiff_snd.sub contDiff_fst)
    exact (contDiff_const.add h).add h
  rw [contDiff_pi]
  intro i
  simp only [precision,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  exact ContDiff.sum fun j _ => (c j i).mul
    (ContDiff.sum fun k _ => (c j k).mul contDiff_const)

theorem dual (R : Matrix (Fin n) (Fin p) ℝ) (z : Vec n) (y : Vec p) :
    dot z (R *ᵥ y) = dot (Rᵀ *ᵥ z) y := by
  change dotProduct z (R *ᵥ y) = dotProduct (Rᵀ *ᵥ z) y
  rw [Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]

theorem equation {a : Pair n} {X : Square n} (inv : backward a * forward a = 1)
    (cov : forward a * (forward a)ᵀ = 1 + X) (z : Vec n) :
    z = precision a z + X *ᵥ precision a z := by
  have e : (forward a)ᵀ * (backward a)ᵀ = 1 := by
    rw [←Matrix.transpose_mul,inv,Matrix.transpose_one]
  nth_rw 1 [← Matrix.one_mulVec (precision a z)]
  rw [← Matrix.add_mulVec,← cov]
  simp only [Matrix.one_mulVec,precision,Matrix.mulVec_mulVec]
  rw [←Matrix.mul_assoc,Matrix.mul_assoc _ (forward a)ᵀ,e,Matrix.mul_one,
    Matrix.mul_eq_one_comm.mp inv,Matrix.one_mulVec]

theorem apply_equation {a : Pair n} {X : Square n} (inv : backward a * forward a = 1)
    (cov : forward a * (forward a)ᵀ = 1 + X) (z v : Vec n) :
    dot v (precision a z) = dot v z - dot v (X *ᵥ precision a z) := by
  have h : dot v z = dot v (precision a z) + dot v (X *ᵥ precision a z) := by
    conv_lhs => rw [equation inv cov z]
    simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]
  exact eq_sub_of_add_eq h.symm

theorem log_eq {a : Pair n} {X : Square n} (inv : backward a * forward a = 1)
    (cov : forward a * (forward a)ᵀ = 1 + X) (z : Vec n) :
    Laplace.lin feature z (energy (backward a)) = (1/2) * dot z (X *ᵥ precision a z) := by
  have d := apply_equation inv cov z z
  have h : dot z (precision a z) = dot (backward a *ᵥ z) (backward a *ᵥ z) := by
    rw [precision,dual,Matrix.transpose_transpose]
  rw [quad,← h]
  linarith only [d]

theorem bilinear (L : Tilt.Lift D I) (X : Square p) (z y : Vec n) :
    dot z (extend L X *ᵥ y) =
      ∑ i, ∑ j, ((right L)ᵀ *ᵥ z) i * X i j * ((right L)ᵀ *ᵥ y) j := by
  rw [extend,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,dual]
  simp only [dot,Matrix.mulVec,dotProduct,mul_sum,mul_assoc]

end Resolvent

end HD44.Six.Counts.SparseRank.TrialPoly
