import HD44.ObsPolySmooth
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

open scoped ContDiff
open Counts.SparseRank.TrialPoly (branch_smooth firstCross)
variable {Q : CovArray p}


def threshold (l x y : Vec p) (σ : I → Bool) (j : Fin p) : ℝ :=
  if h : j ∈ I then if σ ⟨j,h⟩ then l j - (x j+y j) else l j + (x j+y j) else l j

def piece (D : Rows m p) (l x y : Vec p) (σ : I → Bool) :=
  {z : Vec m | ∀ j : I, threshold l x y σ j <
    if σ j then (∑ i,z i * D i j) else -(∑ i,z i * D i j)}

theorem piece_meas (D : Rows m p) (l x y : Vec p) (σ : I → Bool) :
    MeasurableSet (piece D l x y σ) := by
  unfold piece
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  cases h : σ j <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    exact measurableSet_lt measurable_const (by fun_prop)

theorem piece_disjoint (D : Rows m p) (x y : Vec p) {l : Vec p} (ln : ∀ j,0 ≤ l j)
    (σ τ : I → Bool) (ne : σ ≠ τ) : Disjoint (piece D l x y σ) (piece D l x y τ) := by
  apply Set.disjoint_left.mpr
  intro z hz ht
  apply ne
  funext j
  have a := hz j
  have b := ht j
  have h := ln j
  simp only [threshold,dif_pos j.property] at a b
  cases u : σ j <;> cases v : τ j <;> simp [u,v] at a b ⊢ <;> linarith

theorem signed_sum (D : Rows m p) (I : Finset (Fin p)) (Q : CovArray p) (x y : Vec p)
    (rp : 0 < r) : blockEvent D I r Q x y =
      ∑ σ : I → Bool, (stdPi (Fin m)).real (piece D (fun j => r*√(Q j j)) x y σ) := by
  let l := fun j => r*√(Q j j)
  have ln (j) : 0 ≤ l j := by unfold l; positivity
  have eq : {z : Vec m | ∀ j ∈ I,l j < |(∑ i,z i*D i j)+x j+y j|} =
      ⋃ σ : I → Bool,piece D l x y σ := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨fun j => decide (0 ≤ (∑ i,z i*D i j)+x j+y j),?_⟩
      intro j
      have u := h j j.property
      simp only [threshold,dif_pos j.property,decide_eq_true_eq]
      split
      · rename_i a
        rw [abs_of_nonneg a] at u
        linarith
      · rename_i a
        rw [abs_of_neg (lt_of_not_ge a)] at u
        linarith
    · rintro ⟨σ,h⟩ j hj
      have u := h ⟨j,hj⟩
      simp only [threshold,dif_pos hj] at u
      rw [lt_abs]
      split at u <;> first | left; linarith | right; linarith
  unfold blockEvent
  rw [eq]
  exact measureReal_iUnion_fintype (piece_disjoint D x y ln) (piece_meas D l x y)

end Observed
end Cubic
end Osc
end HD44.Six
