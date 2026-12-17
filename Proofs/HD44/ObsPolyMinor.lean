import HD44.GJetFitted
import HD44.ObsPolyFourth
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

abbrev CovArray (p : ℕ) := Fin p → Fin p → ℝ
abbrev Frame (p : ℕ) := Σ m,Rows m p

def submatch (Q : CovArray p) (I : Finset (Fin p)) (r : Frame p) :=
  ∀ i ∈ I,∀ j ∈ I,gram r.2 i j = Q i j

/-- Choose a Gaussian factor for the selected minor, without requiring
a single positive realization of the entire array off the moment curve. -/
def localRows (Q : CovArray p) (I : Finset (Fin p)) : Frame p :=
  if h : ∃ r, submatch Q I r then h.choose else ⟨1,0⟩

theorem local_spec (D : Rows m p) (I : Finset (Fin p)) :
    submatch (gram D) I (localRows (gram D) I) := by
  have h : ∃ r, submatch (gram D) I r := ⟨⟨m,D⟩,by unfold submatch;intros;rfl⟩
  rw [localRows,dif_pos h]
  exact h.choose_spec

def maskRows (D : Rows m p) (I : Finset (Fin p)) : Rows m p :=
  fun i j => if j ∈ I then D i j else 0

theorem mask_rows (eq : ∀ i ∈ I,∀ j ∈ I,gram D i j = gram E i j) :
    gram (maskRows D I) = gram (maskRows E I) := by
  funext i j
  by_cases a : i ∈ I
  · by_cases b : j ∈ I
    · simpa only [gram,maskRows,a,b,if_true] using eq i a j b
    · simp [gram,maskRows,b]
  · simp [gram,maskRows,a]

theorem minor_hits (D : Rows m p) (I : Finset (Fin p)) (r : ℝ) :
    hits (maskRows D I) r I = hits D r I := by
  unfold hits
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  simp [linCol,columnNorm,maskRows,hj]

def cdf (n : ℕ) (Q : CovArray p) (s : ℝ) :=
  partialSum (fun I => hits (localRows Q I).2 s I) univ (order n p)

theorem cdf_gram (D : Rows m p) (s : ℝ) : cdf n (gram D) s = cdfAt n D s := by
  have h : (fun I => hits (localRows (gram D) I).2 s I) = hits D s := by
    funext I
    have g := local_spec D I
    unfold submatch at g
    have a := mask_rows (p:=p) (I:=I) (D:=(localRows (gram D) I).2) (E:=D) g
    have b := hits_gram (p:=p) a s
    exact (minor_hits _ I s).symm.trans ((congrFun b I).trans (minor_hits D I s))
  rw [cdf,h]
  rfl

def levelAt (n : ℕ) (Q : CovArray p) (q a : ℝ) :=
  sInf {s : ℝ | ∃ r : ℚ, s = r ∧ q < (r:ℝ) ∧ a < cdf n Q r}

theorem level_gram (D : Rows m p) (q a : ℝ) :
    levelAt n (gram D) q a = cut n D q a := by
  simp only [levelAt,cdf_gram,cut,crosses]

end Observed
end Cubic
end Osc
end HD44.Six
