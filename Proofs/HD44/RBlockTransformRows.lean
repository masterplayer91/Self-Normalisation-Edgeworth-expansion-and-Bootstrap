import HD44.RBlockTransformInverse
import HD44.RBlockDef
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

theorem row_dot (L : Controlled D I b) (q : ℝ) (z : Vec n) (i : Fin p) :
    dot (liftRow L q i) z = (columnNorm D i/q)*((right L.lift)ᵀ *ᵥ z) i := by
  simp only [dot,liftRow,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_assoc]
  rfl

/-- Writing the covariance perturbation as U H Uᵀ avoids any loss from a
sum over the ambient noise coordinates. Only indices of the minor remain. -/
theorem reduced (sd : safe D) (qp : 0 < q) (L : Controlled D I b) (u : Spec p)
    (z y : Vec n) :
    dot z (extend L.lift (bump Y D x₀ r u) *ᵥ y) =
      ∑ i ∈ I, ∑ j ∈ I, dot (liftRow L q i) z * bumpEntry Y D x₀ r q u i j *
        dot (liftRow L q j) y := by
  rw [bilinear]
  let F (i j : Fin p) := dot (liftRow L q i) z * bumpEntry Y D x₀ r q u i j *
    dot (liftRow L q j) y
  refine Eq.trans (b:=∑ i, ∑ j, F i j) ?_ ?_
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [F]
    rw [row_dot,row_dot,bumpEntry]
    have ni := sd i
    have nj := sd j
    field_simp
    ring
  · symm
    refine Eq.trans (b:=∑ i ∈ I, ∑ j, F i j) ?_ ?_
    · refine sum_congr rfl fun i _ => sum_subset (subset_univ _) ?_
      intro j _ hj
      simp [F,liftRow_zero L q hj,dot]
    · refine sum_subset (subset_univ _) ?_
      intro i _ hi
      simp [F,liftRow_zero L q hi,dot]

theorem projected_smooth (L : Controlled D I b) (q : ℝ) (z : Vec n) :
    ContDiff ℝ ∞ (fun a : Pair n => fun i => dot (liftRow L q i) (precision a z)) := by
  rw [contDiff_pi]
  intro i
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_pi.mp (precision_smooth z) j)

theorem projected {a : Pair n} (sd : safe D) (qp : 0 < q) (L : Controlled D I b) (u : Spec p)
    (inv : backward a * forward a = 1)
    (cov : forward a * (forward a)ᵀ = 1 + extend L.lift (bump Y D x₀ r u)) (z : Vec n) (i : Fin p) :
    dot (liftRow L q i) (precision a z) =
      dot (liftRow L q i) z - ∑ j ∈ I, ∑ k ∈ I,
        dot (liftRow L q i) (liftRow L q j) * bumpEntry Y D x₀ r q u j k *
          dot (liftRow L q k) (precision a z) := by
  rw [apply_equation inv cov,reduced sd qp L]
  refine congrArg (_ - ·) (sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_)
  have h : dot (liftRow L q j) (liftRow L q i) = dot (liftRow L q i) (liftRow L q j) :=
    dotProduct_comm _ _
  rw [h]

end Resolvent

end HD44.Six.Counts.SparseRank.TrialPoly
