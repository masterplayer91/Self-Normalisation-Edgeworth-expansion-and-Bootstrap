import HD44.SignedTransfer
import HD44.DiagonalTests
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false


def cdfAt (n : ℕ) (Y : Rows m p) (s : ℝ) := partialSum (hits Y s) univ (order n p)
theorem cdfAt_cont (n : ℕ) {Y : Rows m p} (sy : safe Y) : Continuous (cdfAt n Y) := by
  unfold cdfAt partialSum layer
  exact continuous_finset_sum _ fun k _ => continuous_const.mul
    (continuous_finset_sum _ fun I _ => hits_cont sy I)

/-- Use a strict rational crossing. The sparse polynomial in probabilities
need not be monotone and its roots need not be unique. -/
def crosses (n : ℕ) (Y : Rows m p) (q a : ℝ) : Set ℝ :=
  {s | ∃ r : ℚ, s = r ∧ q < (r:ℝ) ∧ a < cdfAt n Y r}

def cut (n : ℕ) (Y : Rows m p) (q a : ℝ) := sInf (crosses n Y q a)

theorem crosses_lower (n : ℕ) (Y : Rows m p) (q a : ℝ) : q ∈ lowerBounds (crosses n Y q a) := by
  rintro _ ⟨r,rfl,l,_⟩
  exact l.le

theorem cut_meas (n : ℕ) (q a : ℝ) : Measurable (fun Y : Rows m p => cut n Y q a) := by
  have cr (d : ℝ → Prop) : MeasurableSet {Y : Rows m p | ∃ s ∈ crosses n Y q a, d s} := by
    have eq : {Y : Rows m p | ∃ s ∈ crosses n Y q a, d s} =
        ⋃ r : ℚ, {Y : Rows m p | (q < (r:ℝ) ∧ d r) ∧ a < cdfAt n Y r} := by
      ext Y
      simp only [Set.mem_setOf_eq,crosses,Set.mem_iUnion]
      constructor
      · rintro ⟨_,⟨r,rfl,h,l⟩,u⟩
        exact ⟨r,⟨h,u⟩,l⟩
      · rintro ⟨r,⟨h,u⟩,l⟩
        exact ⟨r,⟨r,rfl,h,l⟩,u⟩
    rw [eq]
    apply MeasurableSet.iUnion
    intro r
    have m : Measurable (fun Y : Rows m p => cdfAt n Y r) := by
      unfold cdfAt partialSum layer
      exact Finset.measurable_sum _ fun k _ => measurable_const.mul
        (Finset.measurable_sum _ fun I _ => hits_meas measurable_id measurable_const I)
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const m)
  have ex : MeasurableSet {Y : Rows m p | (crosses n Y q a).Nonempty} := by
    simpa [Set.Nonempty] using cr (fun _ => True)
  apply measurable_of_Iio
  intro u
  have e : (fun Y : Rows m p => cut n Y q a) ⁻¹' Set.Iio u =
      {Y | ∃ s ∈ crosses n Y q a, s < u} ∪
      ({Y | (crosses n Y q a).Nonempty}ᶜ ∩ { _Y : Rows m p | (0:ℝ) < u}) := by
    ext Y
    by_cases h : (crosses n Y q a).Nonempty
    · simp [cut,h,csInf_lt_iff (show BddBelow (crosses n Y q a) from ⟨_,crosses_lower _ _ _ _⟩) h]
    · simp [cut,Set.not_nonempty_iff_eq_empty.mp h,Real.sInf_empty]
  rw [e]
  exact (cr _).union (ex.compl.inter (MeasurableSet.const _))

theorem cut_eq {Y : Rows m p} (sy : safe Y) (low : cdfAt n Y q ≤ a)
    (high : ∃ u, q < u ∧ a < cdfAt n Y u) : q ≤ cut n Y q a ∧ cdfAt n Y (cut n Y q a) = a := by
  have rat (s : ℝ) (qs : q < s) (hs : a < cdfAt n Y s) :
      ∃ v ∈ crosses n Y q a, v < s := by
    have h := (cdfAt_cont n sy).continuousAt.eventually (lt_mem_nhds hs)
    obtain ⟨l,u,⟨ls,su⟩,i⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
    obtain ⟨r,lo,hi⟩ := exists_rat_btwn (max_lt qs ls)
    exact ⟨r,⟨r,rfl,(max_lt_iff.mp lo).1,
      i ⟨(max_lt_iff.mp lo).2,hi.trans su⟩⟩,hi⟩
  obtain ⟨s,qs,hs⟩ := high
  obtain ⟨v,hv,_⟩ := rat s qs hs
  have ex : (crosses n Y q a).Nonempty := ⟨v,hv⟩
  have le : q ≤ cut n Y q a := le_csInf ex (fun _ h => crosses_lower _ _ _ _ h)
  refine ⟨le,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨v,hv,u⟩ := rat _ (lt_of_le_of_ne le (by rintro e;rw [←e] at h; exact (not_lt.mpr low) h)) h
    exact (not_lt.mpr (csInf_le ⟨_,crosses_lower _ _ _ _⟩ hv)) u
  · by_contra! h
    have he := (cdfAt_cont n sy).continuousAt.eventually (gt_mem_nhds h)
    obtain ⟨l,u,⟨ls,su⟩,i⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
    obtain ⟨v,hv,vu⟩ := exists_lt_of_csInf_lt ex su
    have lv := ls.trans_le (csInf_le ⟨_,crosses_lower _ _ _ _⟩ hv)
    obtain ⟨r,rfl,_,hr⟩ := hv
    exact (not_lt.mpr hr.le) (i ⟨lv,vu⟩)

theorem cut_of_gate {Y : Rows m p} [NeZero m] (g : Winner.Gate Y q η T) (size : δ ≤ η/4)
    (bound : ∀ s, q ≤ s → |cubeRank Y s - cdfAt n Y s| ≤ δ) (pa : padded η a) :
    q ≤ cut n Y q a ∧ cdfAt n Y (cut n Y q a) = a := by
  have ep := g.ep
  refine cut_eq g.safeX (by
    linarith only [ep,pa.1,g.low,size,(abs_le.mp (bound q le_rfl)).1]) ?_
  let t := q + Winner.span η T + 1
  have sp := Winner.span_pos ep g.tp
  have qp := g.qp
  have qt : q < t := by unfold t;linarith
  refine ⟨t,qt,?_⟩
  by_contra! h
  have u := g.range qt.le (by
    linarith only [h,pa.2,size,(abs_le.mp (bound t qt.le)).2])
  unfold t at u
  nlinarith

theorem Control.cut_spec (ctrl : Control Y q η T δ) (pa : padded η a) :
    IsRoot Y q a (cut n Y q a) :=
  cut_of_gate ctrl.gate ctrl.size ctrl.bound pa

theorem Control.cut_error (ctrl : Control Y q η T δ) (pa : padded η a) :
    q * |Winner.inverse Y a - cut n Y q a| ≤ Winner.inverseCost η T * δ :=
  ctrl.any_error pa (ctrl.cut_spec pa)

end SparseRank
end Counts
end HD44.Six
