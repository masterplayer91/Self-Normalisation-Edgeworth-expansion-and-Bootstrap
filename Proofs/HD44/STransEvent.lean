import HD44.STransSolve
import HD44.ObsPolyResponse
import HD44.STransDensity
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

open HD44.Six.Osc.Cubic.Observed (CovArray blockEvent localRows submatch event_minor)

def deviation (D : Rows m p) (a : Vec p) (N : CovArray p) : Square p :=
  Matrix.of fun i j => a i * a j * N i j - gram D i j

def meanShift (L : Tilt.Lift D I) (a x y : Vec p) : Vec m :=
  right L *ᵥ (fun j => a j * (x j + y j))

theorem centered_col (L : Tilt.Lift D I) (a x y : Vec p) (j : Fin p) (hj : j ∈ I)
    (M : Square m) (z : Vec m) :
    Tilt.col D j (M *ᵥ z + meanShift L a x y) =
      Tilt.col D j (M *ᵥ z) + a j * (x j + y j) := by
  have e : Tilt.col D j (M *ᵥ z + meanShift L a x y) =
      Tilt.col D j (M *ᵥ z) + Tilt.col D j (meanShift L a x y) := by
    simp only [Tilt.col,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  rw [e,meanShift,col_right L _ hj]

theorem event_pullback (L : Tilt.Lift D I)
    {a : Vec p} {N R : CovArray p} {M : Square m} (x y : Vec p)
    (ap : ∀ j ∈ I, 0 < a j)
    (h : ∀ j ∈ I, s * √(R j j) * a j = r * columnNorm D j)
    (cov : M * Mᵀ = 1 + extend L (deviation D a N)) :
    blockEvent (localRows N I).2 I s R x y =
      imageMass (fixed D I r) M (meanShift L a x y) := by
  let Y := pullback D M a
  have hy : ∀ i ∈ I, ∀ j ∈ I, gram Y i j = N i j := by
    intro i hi j hj
    rw [show Y = pullback D M a from rfl,pullback_cov L cov hi hj,
      deviation,Matrix.of_apply,add_sub_cancel,
      mul_div_cancel_left₀ _ (mul_ne_zero (ap i hi).ne' (ap j hj).ne')]
  have spec : submatch N I (localRows N I) := by
    have e : ∃ R, submatch N I R := ⟨⟨m,Y⟩,hy⟩
    rw [localRows,dif_pos e]; exact e.choose_spec
  rw [event_minor (I:=I) (D:=(localRows N I).2) (E:=Y)
    (fun i hi j hj => (spec i hi j hj).trans (hy i hi j hj).symm)]
  unfold blockEvent imageMass fixed
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  change s * √(R j j) < |Tilt.col Y j z + x j + y j| ↔ _
  rw [centered_col L a x y j hj, show Y = pullback D M a from rfl,pullback_col,
    ←h j hj,←lt_div_iff₀ (ap j hj)]
  have div (w : ℝ) : |w| / a j = |w / a j| := by rw [abs_div,abs_of_pos (ap j hj)]
  rw [div,add_div,mul_div_cancel_left₀ _ (ap j hj).ne',add_assoc]

end HD44.Six.Counts.SparseRank.TrialPoly.Affine
