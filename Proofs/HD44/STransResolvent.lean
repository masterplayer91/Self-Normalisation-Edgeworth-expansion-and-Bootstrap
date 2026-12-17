import HD44.STransEvent
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly.Affine
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open scoped ContDiff Matrix
open Winner (dot freq spatial)
open Tilt.Jet (Controlled)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t b r s : ℝ} {P : RowLaw p}
variable [NeZero m] [NeZero p] [NeZero n] {I : Finset (Fin p)} {D : Rows m p}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

open Resolvent

def matPrice (D : Rows m p) (q : ℝ) (H : Square p) (i j : Fin p) :=
  q^2 * H i j / (columnNorm D i * columnNorm D j)

def vecPrice (D : Rows m p) (q : ℝ) (a x y : Vec p) (i : Fin p) :=
  q / columnNorm D i * a i * (x i + y i)

theorem reduced (sd : safe D) (qp : 0 < q) (L : Controlled D I b) (H : Square p)
    (z y : Vec m) :
    dot z (extend L.lift H *ᵥ y) =
      ∑ i ∈ I, ∑ j ∈ I, dot (liftRow L q i) z * matPrice D q H i j *
        dot (liftRow L q j) y := by
  rw [bilinear]
  let F (i j : Fin p) := dot (liftRow L q i) z * matPrice D q H i j *
    dot (liftRow L q j) y
  refine Eq.trans (b:=∑ i, ∑ j, F i j) ?_ ?_
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [F]
    rw [row_dot,row_dot,matPrice]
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

theorem projected {A : Pair m} (sd : safe D) (qp : 0 < q)
    (L : Controlled D I b) {H : Square p}
    (inv : backward A * forward A = 1)
    (cov : forward A * (forward A)ᵀ = 1 + extend L.lift H) (z : Vec m) (i : Fin p) :
    dot (liftRow L q i) (precision A z) =
      dot (liftRow L q i) z - ∑ j ∈ I, ∑ k ∈ I,
        dot (liftRow L q i) (liftRow L q j) * matPrice D q H j k *
          dot (liftRow L q k) (precision A z) := by
  rw [apply_equation inv cov,Affine.reduced sd qp L]
  refine congrArg (_ - ·) (sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_)
  have h : dot (liftRow L q j) (liftRow L q i) = dot (liftRow L q i) (liftRow L q j) :=
    dotProduct_comm _ _
  rw [h]

theorem reduce_mean (sd : safe D) (qp : 0 < q) (L : Controlled D I b)
    (a x y : Vec p) (A : Pair m) (z : Vec m) :
    dot (backward A *ᵥ meanShift L.lift a x y) (backward A *ᵥ z) =
      ∑ j ∈ I, vecPrice D q a x y j * dot (liftRow L q j) (precision A z) := by
  have eq : dot (backward A *ᵥ meanShift L.lift a x y) (backward A *ᵥ z) =
      dot (precision A z) (meanShift L.lift a x y) := by
    rw [precision,←dual]
    exact dotProduct_comm _ _
  rw [eq,meanShift,dual]
  let F (j : Fin p) := vecPrice D q a x y j * dot (liftRow L q j) (precision A z)
  refine Eq.trans (b:=∑ j,F j) ?_ ?_
  · apply sum_congr rfl
    intro j _
    dsimp only [F]
    rw [row_dot,vecPrice]
    have nj := sd j
    field_simp
    ring
  · symm
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    simp [F,liftRow_zero L q hj,dot]

end HD44.Six.Counts.SparseRank.TrialPoly.Affine
