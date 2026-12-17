import HD44.TiltMass
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Tilt
variable {m : ℕ}

open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair
variable {n p : ℕ} {D : Rows m p} {I J : Finset (Fin p)}
variable {l l₀ a b c x y : Vec p}

def col (D : Rows m p) (j : Fin p) (z : Vec m) := ∑ i, z i * D i j

def affine (D : Rows m p) (a b c : Vec p) (z : Space m) (j : Fin p) :=
  col D j z.2.2 + a j + z.1 * b j + z.2.1 * c j

def event (D : Rows m p) (I : Finset (Fin p)) (l a b c : Vec p) : Set (Space m) :=
  {z | ∀ j ∈ I, l j < |affine D a b c z j|}

def side (J : Finset (Fin p)) (j : Fin p) : ℝ := if j ∈ J then 1 else -1

def sector (D : Rows m p) (I : Finset (Fin p)) (l a b c : Vec p)
    (J : Finset (Fin p)) : Set (Space m) :=
  {z | ∀ j ∈ I, l j < side J j * affine D a b c z j}

lemma meas_event : MeasurableSet (event D I l a b c) := by
  unfold event
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (by unfold affine col; fun_prop)

lemma meas_sector : MeasurableSet (sector D I l a b c J) := by
  unfold sector
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (by unfold affine col; fun_prop)

lemma sign_unique (lp : ∀ j ∈ I, 0 ≤ l j) (hj : J ∈ I.powerset)
    {z : Space m} (hz : z ∈ sector D I l a b c J) :
    J = I.filter (fun j => 0 < affine D a b c z j) := by
  ext j
  rw [mem_filter]
  constructor
  · intro h
    have i := mem_powerset.mp hj h
    have q := hz j i
    simp only [side, if_pos h, one_mul] at q
    exact ⟨i, (lp j i).trans_lt q⟩
  · rintro ⟨i,h⟩
    by_contra jn
    have q := hz j i
    simp only [side, if_neg jn, neg_one_mul] at q
    linarith [lp j i]

theorem pieces (D : Rows m p) (a b c : Vec p) (lp : ∀ j ∈ I, 0 ≤ l j) :
    (law m).real (event D I l a b c) =
      ∑ J ∈ I.powerset, (law m).real (sector D I l a b c J) := by
  have decomp : event D I l a b c = ⋃ J ∈ I.powerset, sector D I l a b c J := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨I.filter (fun j => 0 < affine D a b c z j),
        mem_powerset.mpr (filter_subset _ _), ?_⟩
      intro j hj
      have e := h j hj
      by_cases g : 0 < affine D a b c z j
      · simpa [side,hj,g,abs_of_pos g] using e
      · simpa [side,hj,g,abs_of_nonpos (le_of_not_gt g)] using e
    · rintro ⟨J,_,hz⟩ j hj
      refine (hz j hj).trans_le ?_
      unfold side
      split
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
  rw [decomp]
  refine measureReal_biUnion_finset ?_ (fun _ _ => meas_sector)
  intro J hj K hk ne
  exact Set.disjoint_left.mpr fun _ h g =>
    ne ((sign_unique lp hj h).trans (sign_unique lp hk g).symm)

end Tilt

end HD44.Six.Counts.SparseRank
