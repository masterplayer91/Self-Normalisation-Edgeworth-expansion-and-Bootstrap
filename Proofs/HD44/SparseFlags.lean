import HD44.SparseInverse
import HD44.Comparison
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

/-- Test a column using the sparse CDF, clipped only below the lower
chart. This avoids a measurability or uniqueness premise on chosen roots. -/
def flags (Y : Rows n p) (q t : ℝ) : Finset (Fin p) :=
  univ.filter fun j => q < |component Y j| ∧ t < sparse Y (max q |component Y j|)

omit [NeZero p] [NeZero n] in
theorem clear (Y : Rows n p) (q t : ℝ) : flags Y q t = ∅ ↔
    ∀ j, q < |component Y j| → sparse Y (max q |component Y j|) ≤ t := by
  simp [flags,Finset.filter_eq_empty_iff]

omit [NeZero n] in
theorem Control.below (h : Control Y q η T δ) (low : η/4 ≤ t) (v : flags Y q (t-δ) = ∅) :
    rawRank Y ≤ t := by
  have a := (clear _ _ _).mp v
  unfold rawRank maximum
  obtain ⟨j,_,he⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p))
    (fun j => coordScore .absolute (component Y j))
  rw [he]
  change cubeRank Y |component Y j| ≤ t
  rcases lt_or_ge q |component Y j| with pos|neg
  · refine (cube_mono _ h.gate.safeX (le_max_right q _)).trans ?_
    linarith only [a j pos,(abs_le.mp (h.bound _ (le_max_left q |component Y j|))).2]
  exact (cube_mono _ h.gate.safeX neg).trans (by linarith only [h.gate.ep,h.gate.low,low])

omit [NeZero n] in
theorem Control.above (h : Control Y q η T δ) (low : η/4 ≤ t) (v : rawRank Y ≤ t) :
    flags Y q (t+δ) = ∅ := by
  apply (clear _ _ _).mpr
  intro j _
  have g : cubeRank Y (max q |component Y j|) ≤ t := by
    rcases le_total q |component Y j| with le|le
    · rw [max_eq_right le]
      refine (cube_mono _ h.gate.safeX ?_).trans v
      exact Finset.le_sup' (fun j => coordScore .absolute (component Y j)) (mem_univ j)
    rw [max_eq_left le]; linarith only [h.gate.low,h.gate.ep,low]
  linarith only [g,(abs_le.mp (h.bound _ (le_max_left q |component Y j|))).1]

variable {ν : ProbabilityMeasure ℝ}

theorem weighted_failure (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (r : goalRate n p < window η M K T κ) (g : Mill.design P M Y)
    (hv : ν = Wild45.W₁ ∨ ν = Wild45.W₂) :
    (sample ν n).real {w | ¬Control (weighted (trim Y) w) q η T
      (fee M K T κ * goalRate n p)} ≤ 4 * goalRate n p := by
  have wt : Wild45.Weight ν := by rcases hv with rfl|rfl;exact Wild45.weight1;exact Wild45.weight2
  have bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ 4 := by
    rcases hv with rfl|rfl;exact support1;exact support2
  refine (real_ae ?_).trans (calm_exception wt (by norm_num : (0:ℝ) < 4) bn g)
  filter_upwards [support_sample (n:=n) bn] with w hw
  intro bad calmw
  have cap (i) : |w i| ≤ 4 := by rw [←hw i];exact cap_core (by norm_num) _
  exact bad (uniform_control mn ep kp ku law loc lo r
    (close_weighted (regime mn kp (lt_min_iff.mp r).1).small g cap calmw))

variable {Ω : Type} [MeasurableSpace Ω] {D : Ω → Rows n p} {v : Ω → ℝ}

omit [NeZero p] [NeZero n] in
theorem hits_meas (dm : Measurable D) (vm : Measurable v) (I : Finset (Fin p)) :
    Measurable (fun z => hits (D z) (v z) I) := by
  have e : MeasurableSet {z : Ω × Vec n | ∀ j ∈ I, v z.1 < |linCol (D z.1) j z.2|} := by
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (vm.comp measurable_fst) (by unfold linCol columnNorm; fun_prop)
  exact (measurable_measure_prodMk_left (ν:=stdPi (Fin n)) e).ennreal_toReal

omit [NeZero p] [NeZero n] in
theorem flags_meas (dm : Measurable D) (vm : Measurable v) (I : Finset (Fin p)) :
    MeasurableSet ((fun z => flags (D z) q (v z)) ⁻¹' {I}) := by
  have e (j : Fin p) : Measurable (fun z => sparse (D z) (max q |component (D z) j|)) := by
    have f : Measurable (fun z => max q |component (D z) j|) := by
      unfold component columnNorm;fun_prop
    unfold sparse partialSum layer
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul
      (Finset.measurable_sum _ fun J _ => hits_meas dm f J)
  let f := fun j => {z | q < |component (D z) j| ∧ v z < sparse (D z) (max q |component (D z) j|)}
  have eq : (fun z => flags (D z) q (v z)) ⁻¹' {I} =
      ⋂ j, (if j ∈ I then f j else (f j)ᶜ) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Finset.ext_iff,flags,mem_filter,
      mem_univ,true_and,Set.mem_iInter]
    exact forall_congr' fun j => by by_cases h : j ∈ I <;> simp [f,h]
  rw [eq]
  apply MeasurableSet.iInter
  intro j
  have h : MeasurableSet (f j) := (measurableSet_lt measurable_const
    (show Measurable (fun z => |component (D z) j|) by unfold component columnNorm;fun_prop)).inter
    (measurableSet_lt vm (e j))
  split
  · exact h
  · exact h.compl

end SparseRank
end Counts
end HD44.Six
