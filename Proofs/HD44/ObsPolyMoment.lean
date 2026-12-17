import HD44.ObsPolyResponse
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

def addCenter (P : RowLaw p) (n : ℕ) (x : Slot p → ℝ) (s : Slot p) :=
  delta P n s + x s
def scatter (P : RowLaw p) (n : ℕ) (x : Slot p → ℝ) : CovArray p :=
  fun i j => n*correl P i j +
    (addCenter P n x (.cov i j) + addCenter P n x (.cov j i))/(2*mu n p^2)

theorem add_center (P : RowLaw p) (Y : Rows n p) (s : Slot p) :
    addCenter P n (centered P Y) s = Slot.increment P Y s := by
  rw [addCenter,centered];ring

theorem scatter_exact (P : RowLaw p) (Y : Rows n p) :
    scatter P n (centered P Y) = gram (trim Y) := by
  funext i j
  have sy : gram (trim Y) j i = gram (trim Y) i j := by
    simp only [gram,mul_comm (trim Y _ j)]
  have mp := mu_pos (n:=n) (p:=p)
  rw [scatter,add_center,add_center,Slot.increment,Slot.increment,v2,v2,
    sy,corr_symm P j i]
  field_simp
  ring

def co4 (n : ℕ) (Q : CovArray p) (q a : ℝ) (I : Finset (Fin p)) (t : Jet.Tuple p 4) :=
  Steps.jet [Jet.v (t 0), Jet.v (t 1), Jet.v (t 2), Jet.v (t 3)] (responseAt n Q q a I) 0 / 24

def co33 (n : ℕ) (Q : CovArray p) (q a : ℝ) (I : Finset (Fin p)) (t : Jet.Tuple p 6) :=
  Steps.jet [Jet.v (t 0), Jet.v (t 1), (2:ℝ) • Jet.v (t 2),Jet.w (t 3),Jet.w (t 4),
    (2:ℝ) • Jet.w (t 5)] (responseAt n Q q a I) 0 / 144

def coord4 (P : RowLaw p) (n : ℕ) (x : Slot p → ℝ) (t : Jet.Tuple p 4) :=
  addCenter P n x (.fourth (t 0) (t 1) (t 2) (t 3))
def coord33 (P : RowLaw p) (n : ℕ) (x : Slot p → ℝ) (t : Jet.Tuple p 6) :=
  addCenter P n x (.third (t 0) (t 1) (t 2)) * addCenter P n x (.third (t 3) (t 4) (t 5))

theorem coord4_exact (P : RowLaw p) (Y : Rows n p) (t : Jet.Tuple p 4) :
    coord4 P n (centered P Y) t = Correction.value Y (Jet.single4 t) := by
  rw [coord4,add_center]; rfl

theorem coord33_exact (P : RowLaw p) (Y : Rows n p) (t : Jet.Tuple p 6) :
    coord33 P n (centered P Y) t = Correction.value Y (Jet.paired6 t) := by
  rw [coord33,add_center,add_center]; rfl

end Observed
end Cubic
end Osc
end HD44.Six
