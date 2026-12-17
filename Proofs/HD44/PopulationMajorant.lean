import HD44.SixthContraction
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

variable [NeZero n] [NeZero p] {F : Mat p} {P : RowLaw p} {M q η T B α : ℝ}

lemma clipped_norm (n : ℕ) [NeZero n] (x : Vec p) :
    ‖Osc.clip n x‖ ≤ cutoff n p := by
  have cp := cut_pos (n:=n) (p:=p)
  rw [pi_norm_le_iff_of_nonneg cp.le]
  intro j
  rw [Real.norm_eq_abs,Osc.clip,core]
  split
  · rw [abs_zero]; exact cp.le
  next h => exact le_of_not_gt h

theorem raw_integrable (h : Central n (rowsOf F) q η T α) (P : RowLaw p)
    (hi : I.card ≤ order n p) :
    Integrable (fun x => d4 n q α (rowsOf F) (Osc.clip n x) I) (P : Measure (Vec p)) ∧
    Integrable (fun z : Params p => d33 n q α (rowsOf F) (Osc.clip n z.1) (Osc.clip n z.2) I)
      ((P : Measure (Vec p)).prod (P : Measure (Vec p))) := by
  have cm := Osc.clip_meas (p:=p) (n:=n)
  have c1 := h.fourth_cont I
  have c2 := h.paired_cont I
  simp only [h.fourth_eq,h.paired_eq,truncateAt,if_pos hi] at c1 c2
  refine ⟨bounded_integral _ cm (clipped_norm n) c1,?_⟩
  let X : Params p → Params p := fun z => (Osc.clip n z.1,Osc.clip n z.2)
  have mx : Measurable X := (cm.comp measurable_fst).prodMk (cm.comp measurable_snd)
  have b (z) : ‖X z‖ ≤ cutoff n p := by
    rw [Prod.norm_def]
    exact max_le (clipped_norm n z.1) (clipped_norm n z.2)
  exact bounded_integral _ mx b c2

def PointBound (n : ℕ) (F : Mat p) (q α M B : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
  ∃ w : Fin p → ℝ, (∀ j, 0 ≤ w j) ∧
    (1 + M) * (∑ j, w j) ≤ Dsize n p ^ 3 * cover (table F q) (B/2) I ∧
    ∀ x y : Vec p,
      |d4 n q α (rowsOf F) (Osc.clip n x) I + d4 n q α (rowsOf F) (Osc.clip n y) I +
        d33 n q α (rowsOf F) (Osc.clip n x) (Osc.clip n y) I| ≤ major6 w x + major6 w y

theorem raw_bound_of_point (h : Central n (rowsOf F) q η T α)
    (mom : Sixth (P : Measure (Vec p)) M) (bound : PointBound n F q α M B) :
    RawBound P n F q α B := by
  intro I ne hi
  obtain ⟨w,wn,size,pt⟩ := bound I ne hi
  obtain ⟨fi,gi⟩ := raw_integrable h P hi
  exact (weighted_pair mom wn fi gi pt).trans size

theorem population_size (h : Central n (rowsOf F) q η T α)
    (mom : Sixth (P : Measure (Vec p)) M) (rs : goalRate n p ≤ 1)
    (bound : PointBound n F q α M B) :
    JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q α) :=
  (pop_size_iff h P rs).mpr (raw_bound_of_point h mom bound)

end Tilt

end HD44.Six.Counts.SparseRank
