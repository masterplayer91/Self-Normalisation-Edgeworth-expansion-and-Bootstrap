import HD44.ObsPolyMinor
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

def blockEvent (D : Rows m p) (I : Finset (Fin p)) (r : ℝ) (Q : CovArray p)
    (x y : Vec p) :=
  (stdPi (Fin m)).real {z | ∀ j ∈ I,
    r * √(Q j j) < |(∑ i,z i*D i j)+x j+y j|}

theorem event_minor (eq : ∀ i ∈ I,∀ j ∈ I, gram D i j = gram E i j)
    (r : ℝ) (Q : CovArray p) (x y : Vec p) :
    blockEvent D I r Q x y = blockEvent E I r Q x y := by
  let S := {z : Vec p | ∀ j ∈ I, r * √(Q j j) < |z j+x j+y j|}
  have sm : MeasurableSet S := by
    unfold S
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (by fun_prop)
  have t (m : ℕ) (R : Rows m p) : blockEvent R I r Q x y =
      (stdPi (Fin m)).real {z | (fun j => ∑ i,z i*maskRows R I i j) ∈ S} := by
    unfold blockEvent
    congr 1
    ext z
    simp only [S,Set.mem_setOf_eq]
    apply forall_congr';intro j
    apply forall_congr';intro hj
    simp [maskRows,hj]
  rw [t m D,t k E]
  exact law_gram (mask_rows eq) S sm

def append (Q : CovArray p) (z : Params p) : CovArray p :=
  fun i j => Q i j + z.1 i*z.1 j + z.2 i*z.2 j

def responseAt (n : ℕ) (Q : CovArray p) (q a : ℝ) (I : Finset (Fin p)) (z : Params p) :=
  blockEvent (localRows Q I).2 I (levelAt n (append Q z) q a) (append Q z) z.1 z.2

theorem response_gram (D : Rows m p) (q a : ℝ) (I : Finset (Fin p)) :
    responseAt n (gram D) q a I = Jet.response n D q a I := by
  funext z
  have e : append (gram D) z = gram (extendRows D z.1 z.2 1 1) := by
    funext i j; simp [append,extended_gram]
  rw [responseAt,e,level_gram,
    event_minor (I:=I) (D:=(localRows (gram D) I).2) (E:=D) (local_spec D I)]
  simp only [Jet.response,probe,blockEvent,norm_gram,one_mul]

end Observed
end Cubic
end Osc
end HD44.Six
