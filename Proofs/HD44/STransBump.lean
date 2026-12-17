import HD44.STransShape
import HD44.STransResolvent
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Counts.SparseRank
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly (Coord Arr Square Pair backward forward feature energy liftRow fixed)
open TrialPoly.Resolvent (precision)
open Winner (dot freq)
open Tilt.Jet (Controlled)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t b r s : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {I : Finset (Fin p)} {D : Rows p p}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
variable {x₀ : Slot p → ℝ} {diag : Bool}

open TrialPoly.Affine (deviation matPrice vecPrice meanShift)

def affineBump (P : RowLaw p) (n : ℕ) (D : Rows p p) (r : ℝ) (diag : Bool)
    (u : Full p) : Square p :=
  deviation D (scale P n D r u) (numer P n diag u)

theorem affineBump_eq (P : RowLaw p) (n : ℕ) (D : Rows p p) (r : ℝ) (diag : Bool)
    (u : Full p) (i j : Fin p) :
    affineBump P n D r diag u i j = bump P n D r diag u i j := by
  rw [affineBump,deviation,Matrix.of_apply,bump]
  ring

theorem affineH_eq (P : RowLaw p) (n : ℕ) (D : Rows p p) (r q : ℝ) (diag : Bool)
    (u : Full p) (i j : Fin p) :
    matPrice D q (affineBump P n D r diag u) i j = Hentry P n D r q diag u i j := by
  rw [matPrice,affineBump_eq,Hentry]

theorem affineBump_smooth (eq : scatter P n x₀ = gram D) (sd : safe D)
    (rp : 0 < r) (diag : Bool) (i j : Fin p) :
    ContDiffAt ℝ ∞ (fun u => affineBump P n D r diag u i j) ((x₀,0),r) :=
  (((affine_scale_smooth eq sd rp i).mul (affine_scale_smooth eq sd rp j)).mul
    (contDiff_pi.mp (contDiff_pi.mp (affine_numer_smooth P n diag) i) j).contDiffAt).sub
      contDiffAt_const

theorem affineBump_zero (eq : scatter P n x₀ = gram D) (sd : safe D)
    (rp : 0 < r) (diag : Bool) :
    affineBump P n D r diag ((x₀,0),r) = 0 := by
  ext i j
  simp [affineBump_eq,bump,affine_scale_one eq sd rp,affine_numer_base eq]

theorem affineBump_symm (P : RowLaw p) (n : ℕ) (D : Rows p p) (r : ℝ)
    (diag : Bool) (u : Full p) :
    (affineBump P n D r diag u)ᵀ = affineBump P n D r diag u := by
  ext i j
  simp only [Matrix.transpose_apply,affineBump_eq,bump,affine_numer_symm P n diag u j i,
    gram,mul_comm (D _ j)]
  ring

def affineFirst (diag : Bool) (u : Full p) : Vec p :=
  if diag then 0 else u.1.2.1

def affineSecond (diag : Bool) (u : Full p) : Vec p :=
  if diag then 0 else u.1.2.2

def affineShift (P : RowLaw p) (n : ℕ) (L : Tilt.Lift D I) (r : ℝ)
    (diag : Bool) (u : Full p) : Vec p :=
  meanShift L (scale P n D r u) (affineFirst diag u) (affineSecond diag u)

theorem affineM_eq (P : RowLaw p) (n : ℕ) (D : Rows p p) (r q : ℝ)
    (diag : Bool) (u : Full p) (i : Fin p) :
    vecPrice D q (scale P n D r u) (affineFirst diag u) (affineSecond diag u) i =
      mentry P n D r q diag u i := by
  cases diag <;> simp [mentry,center,affineFirst,affineSecond,vecPrice]
  ring

theorem affineShift_zero (P : RowLaw p) (n : ℕ) (L : Tilt.Lift D I) (r : ℝ)
    (diag : Bool) (x₀ : Slot p → ℝ) :
    affineShift P n L r diag ((x₀,0),r) = 0 := by
  ext i
  cases diag <;> simp [affineShift,meanShift,affineFirst,affineSecond,Matrix.mulVec,dotProduct]

theorem affineShift_smooth (eq : scatter P n x₀ = gram D) (sd : safe D) (rp : 0 < r)
    (L : Tilt.Lift D I) (diag : Bool) :
    ContDiffAt ℝ ∞ (affineShift P n L r diag) ((x₀,0),r) := by
  have sf : ContDiff ℝ ∞ (affineFirst (p:=p) diag) := by
    cases diag
    · exact contDiff_fst.snd.fst
    · exact contDiff_const
  have ss : ContDiff ℝ ∞ (affineSecond (p:=p) diag) := by
    cases diag
    · exact contDiff_fst.snd.snd
    · exact contDiff_const
  rw [contDiffAt_pi]
  intro i
  simp only [affineShift,meanShift,Matrix.mulVec,dotProduct]
  exact ContDiffAt.sum fun j _ => contDiffAt_const.mul
    ((affine_scale_smooth eq sd rp j).mul
      (((contDiff_pi.mp sf j).add (contDiff_pi.mp ss j)).contDiffAt))

end HD44.Six.Osc.Cubic.Observed.Canon
