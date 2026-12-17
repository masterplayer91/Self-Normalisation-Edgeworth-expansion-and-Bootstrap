import HD44.SActiveCount
import HD44.RBlockCostsObservedDef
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
open HD44.Six.Counts.SparseRank.TrialPoly (basisVec covar)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {n p d : ℕ} {I : Finset (Fin p)} {Q R : CovArray p}

/-- Directions that can contribute on one minor. Higher empirical moment
slots are absent because this block is evaluated before contraction. -/
def activeLetters (d : ℕ) (I : Finset (Fin p)) :
    Finset (Option (Slot p ⊕ (Fin d × Fin p))) :=
  insert none (((I ×ˢ I).image fun ij => some (.inl (covar ij))) ∪
    (((univ : Finset (Fin d)) ×ˢ I).image fun a => some (.inr a)))

theorem activeLetters_size (hd : d ≤ 6) (ne : I.Nonempty) :
    1 + ((activeLetters d I).card:ℝ) ≤ TrialPoly.branching 7 I.card := by
  have hc : (activeLetters d I).card ≤ I.card * I.card + d * I.card + 1 := by
    unfold activeLetters
    refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact card_image_le.trans (by rw [card_product])
    · exact card_image_le.trans (by rw [card_product,card_univ,Fintype.card_fin])
  have h : (activeLetters d I).card ≤ I.card * I.card + 6 * (I.card*I.card) + 1 := by
    refine hc.trans (Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _)
    exact Nat.mul_le_mul hd (Nat.le_mul_of_pos_left _ ne.card_pos)
  have e : ((activeLetters d I).card:ℝ) ≤ (I.card:ℝ) * I.card + 6 * (I.card*I.card:ℝ) + 1 := by
    exact_mod_cast h
  unfold TrialPoly.branching
  linarith

theorem active_none : (none : Option (Slot p ⊕ (Fin d × Fin p))) ∈ activeLetters d I :=
  mem_insert_self _ _

theorem active_cov {i j : Fin p} (hi : i ∈ I) (hj : j ∈ I) :
    some (.inl (Slot.cov i j)) ∈ activeLetters d I :=
  mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩))

theorem active_dir (a : Fin d) {j : Fin p} (hj : j ∈ I) :
    some (.inr (a,j)) ∈ activeLetters d I :=
  mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(a,j),mem_product.mpr ⟨mem_univ _,hj⟩,rfl⟩))

/-- Both successful and fallback choices of the local Gaussian factor
depend on the selected entries alone. -/
theorem selected_rows_eq (h : ∀ i ∈ I, ∀ j ∈ I,Q i j = R i j) :
    localRows Q I = localRows R I := by
  have e : submatch Q I = submatch R I := by
    funext F
    unfold submatch
    exact propext (forall_congr' fun i => forall_congr' fun hi =>
      forall_congr' fun j => forall_congr' fun hj => by rw [h i hi j hj])
  unfold localRows
  simp only [e]

theorem selected_event_eq {m : ℕ} (D : Rows m p) {r : ℝ} {u v : Params p}
    (he : ∀ j ∈ I,u.1 j = v.1 j ∧ u.2 j = v.2 j) (h : ∀ j ∈ I,Q j j = R j j) :
    blockEvent D I r Q u.1 u.2 = blockEvent D I r R v.1 v.2 := by
  unfold blockEvent
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  apply forall_congr';intro j
  apply forall_congr';intro hj
  rw [h j hj,(he j hj).1,(he j hj).2]

end HD44.Six.Osc.Cubic.Observed
