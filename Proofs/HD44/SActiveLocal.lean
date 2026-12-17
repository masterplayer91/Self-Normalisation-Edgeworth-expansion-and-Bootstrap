import HD44.SActiveLabels
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet
open HD44.Six.Counts.SparseRank.TrialPoly (basisVec covar pulse)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {n p d : ℕ} {I : Finset (Fin p)} {Q R : CovArray p}

namespace Active
abbrev Domain (p : ℕ) := ((Slot p → ℝ) × Params p) × ℝ
abbrev Letter (d p : ℕ) := Option (Slot p ⊕ (Fin d × Fin p))

/-- A local experiment uses just the covariance submatrix, threshold
level and the mean coordinates indexed by the submatrix. -/
def Predictable (I : Finset (Fin p)) (g : Domain p → ℝ) :=
  ∀ u v, u.2 = v.2 →
    (∀ i ∈ I,∀ j ∈ I,u.1.1 (.cov i j) = v.1.1 (.cov i j)) →
    (∀ j ∈ I,u.1.2.1 j = v.1.2.1 j ∧ u.1.2.2 j = v.1.2.2 j) → g u = g v

theorem diagonal (P : RowLaw p) (n : ℕ) [NeZero n] [NeZero p] (I : Finset (Fin p)) :
    Predictable I (fun u => hits (localRows (append (scatter P n u.1.1) u.1.2) I).2 u.2 I) := by
  intro u v e h t
  dsimp only
  have eq : localRows (append (scatter P n u.1.1) u.1.2) I =
      localRows (append (scatter P n v.1.1) v.1.2) I := by
    apply selected_rows_eq
    intro i hi j hj
    simp only [append,scatter,addCenter,h i hi j hj,h j hj i hi,
      (t i hi).1,(t i hi).2,(t j hj).1,(t j hj).2]
  rw [eq,e]

theorem direct (P : RowLaw p) (n : ℕ) [NeZero n] [NeZero p] (I : Finset (Fin p)) :
    Predictable I (fun u => blockEvent (localRows (scatter P n u.1.1) I).2 I u.2
      (append (scatter P n u.1.1) u.1.2) u.1.2.1 u.1.2.2) := by
  intro u v e h t
  dsimp only
  have eq (i : Fin p) (hi : i ∈ I) (j : Fin p) (hj : j ∈ I) :
      scatter P n u.1.1 i j = scatter P n v.1.1 i j := by
    simp only [scatter,addCenter,h i hi j hj,h j hj i hi]
  rw [selected_rows_eq eq,e]
  apply selected_event_eq _ t
  intro j hj
  simp only [append,eq j hj j hj,(t j hj).1,(t j hj).2]

variable {g : Domain p → ℝ} {L : Fin d → Fin p → Params p}
variable (f : Jet.Frame (Letter d p) (Domain p))

theorem supported (hg : Predictable I g) (sl : SingleLane L) (a : ℝ)
    (cov : ∀ i,f.axis (some (.inl i)) = ((basisVec i,0),0))
    (dir : ∀ i j,f.axis (some (.inr (i,j))) = ((0,a • L i j),0)) :
    f.Supported (activeLetters d I) g := by
  rintro (_|(_|⟨l,j⟩)) hi x t
  · exact (hi active_none).elim
  · rename_i u
    rw [cov]
    apply hg
    · simp
    · intro i hi' j hj
      have no : u ≠ Slot.cov i j := by
        rintro rfl
        exact hi (active_cov hi' hj)
      simp [basisVec,no]
    · simp
  · rw [dir]
    apply hg
    · simp
    · simp
    · intro i hi'
      have ne : i ≠ j := by rintro rfl;exact hi (active_dir l hi')
      simp [(sl l j i ne).1,(sl l j i ne).2]

theorem marked [NeZero p] (k : Fin p) {s : ℝ} (hs : 0 ≤ s)
    (vert : f.mark none = 0)
    (cov : ∀ i,f.mark (some (.inl i)) = mark k s i)
    (dir : ∀ ij,f.mark (some (.inr ij)) = pulse k s ij.2) :
    ∀ i ∈ activeLetters d I, f.mark i ≤ 4 * ∑ j ∈ I,pulse k s j := by
  have sn := TrialPoly.pulse_sum_nn hs I k
  intro i hi
  rcases mem_insert.mp hi with rfl | h
  · rw [vert];positivity
  rcases mem_union.mp h with h|h
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [cov]
    exact TrialPoly.active_mark hs k a ha
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [dir]
    have h' := single_le_sum (s:=I) (f:=pulse k s)
      (fun j _ => by unfold pulse;split;exact hs;exact le_rfl) (mem_product.mp ha).2
    exact h'.trans (le_mul_of_one_le_left sn (by norm_num))

end Active
end HD44.Six.Osc.Cubic.Observed
