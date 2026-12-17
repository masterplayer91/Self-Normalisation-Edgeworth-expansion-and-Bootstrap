import HD44.DensityTarget
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c C M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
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

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows p p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}

namespace Canon
open TrialPoly (Coord basisVec liftRow fixed pulse)
open Winner (dot freq)
variable {d : ℕ} {L : Fin d → Fin p → Params p}

abbrev Input (p : ℕ) := (Slot p → ℝ) × Params p
abbrev Full (p : ℕ) := Input p × ℝ
abbrev Axis (p d : ℕ) := Option (Slot p ⊕ (Fin d × Fin p))
def raw (P : RowLaw p) (n : ℕ) (u : Full p) := scatter P n u.1.1
def moved (P : RowLaw p) (n : ℕ) (u : Full p) := append (raw P n u) u.1.2
def numer (P : RowLaw p) (n : ℕ) (diag : Bool) (u : Full p) :=
  if diag then moved P n u else raw P n u
def gauss (P : RowLaw p) (n : ℕ) (diag : Bool) (I : Finset (Fin p)) (u : Full p) :=
  if diag then hits (localRows (moved P n u) I).2 u.2 I
  else blockEvent (localRows (raw P n u) I).2 I u.2 (moved P n u) u.1.2.1 u.1.2.2
def rank (P : RowLaw p) (n : ℕ) [NeZero n] (u : Full p) := cdf n (moved P n u) u.2
def scale (P : RowLaw p) (n : ℕ) (D : Rows p p) (r : ℝ) (u : Full p) (i : Fin p) :=
  r*columnNorm D i / (u.2*√(moved P n u i i))
def bump (P : RowLaw p) (n : ℕ) (D : Rows p p) (r : ℝ) (diag : Bool)
    (u : Full p) (i j : Fin p) :=
  numer P n diag u i j * scale P n D r u i * scale P n D r u j - gram D i j
def Hentry (P : RowLaw p) (n : ℕ) (D : Rows p p) (r q : ℝ) (diag : Bool)
    (u : Full p) (i j : Fin p) :=
  q^2 * bump P n D r diag u i j / (columnNorm D i * columnNorm D j)
def center (P : RowLaw p) (n : ℕ) (D : Rows p p) (r : ℝ) (diag : Bool)
    (u : Full p) (i : Fin p) :=
  if diag then 0 else (u.1.2.1 i + u.1.2.2 i) * scale P n D r u i
def mentry (P : RowLaw p) (n : ℕ) (D : Rows p p) (r q : ℝ) (diag : Bool)
    (u : Full p) (i : Fin p) :=
  q * center P n D r diag u i / columnNorm D i
def vector (n : ℕ) (q : ℝ) (L : Fin d → Fin p → Params p) : Axis p d → Full p
  | none => (0,q⁻¹)
  | some (.inl s) => ((basisVec s,0),0)
  | some (.inr (i,j)) => ((0,(√(n:ℝ)/q) • L i j),0)
def axes (n : ℕ) (q : ℝ) (L : Fin d → Fin p → Params p) (l : Fin p) (s : ℝ)
    (sn : 0 ≤ s) : Jet.Frame (Axis p d) (Full p) where
  axis := vector n q L
  mark
    | none => 0
    | some (.inl i) => mark l s i
    | some (.inr (_,j)) => pulse l s j
  nn i := by
    rcases i with _ | (i|⟨i,j⟩)
    · exact le_rfl
    · exact mark_nn l sn i
    · simp only [pulse]; split <;> first | exact sn | exact le_rfl
abbrev Feat (n : ℕ) := Coord n ⊕ Fin n
def mixFeature : Feat n → Vec n → ℝ
  | .inl (i,j),z => z i * z j
  | .inr i,z => z i
def mixPot (S : Set (Vec n)) (E : Feat n → ℝ) :=
  Laplace.transform (freq n) mixFeature (S.indicator 1) E
def coeff (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (I : Finset (Fin p))
    (L : Fin d → Fin p → Params p) (t : Jet.Tuple p d) (x : Slot p → ℝ) :=
  jet (List.ofFn fun i => L i (t i)) (responseAt n (scatter P n x) q a I) 0 / mu n p ^ d
def costSum (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (I : Finset (Fin p))
    (L : Fin d → Fin p → Params p) (x : Slot p → ℝ) (l : Fin p) (s : ℝ) (sn : 0 ≤ s) :=
  let f := slotFrame (mark l s) (mark_nn l sn)
  ∑ t : Jet.Tuple p d, (f.cost x 4 true (coeff P n q a I L t) +
     (∑ i, pulse l s (t i)) * f.cost x 4 false (coeff P n q a I L t))
