import HD44.ObsPolyBias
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
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

/-- Exact expectation of the empirical increment used by the observed path. -/
def delta (P : RowLaw p) (n : ℕ) (s : Slot p) :=
  ∫ y, Slot.increment P y s ∂sample P n

theorem delta_eq {s : Slot p} (l : 2 ≤ deg e) (u : deg e ≤ 4)
    (eq : ∀ y : Rows n p, Slot.increment P y s = c + ∑ i, atom n e (y i)) :
    delta P n s = c + n*(∫ x,atom n e x ∂(P:Measure (Vec p))) := by
  let f := atom n e
  have fi := atom_int P n l u
  have pr := fun i : Fin n => sample_row_preserving P i
  have ui (i : Fin n) (_ : i ∈ univ) : Integrable (fun x => f (x i)) (sample P n) :=
    ((pr i).integrable_comp fi.aestronglyMeasurable).mpr fi
  have eq' (i : Fin n) : (∫ x, f (x i) ∂sample P n) = ∫ y, f y ∂(P:Measure (Vec p)) := by
    have t := integral_map (μ:=sample P n) (f:=f) (pr i).measurable.aemeasurable
      (by rw [(pr i).map_eq];exact fi.aestronglyMeasurable)
    rw [(pr i).map_eq] at t
    exact t.symm
  unfold delta
  simp_rw [eq]
  rw [integral_add (integrable_const _) (integrable_finset_sum _ ui),integral_finset_sum _ ui]
  simp_rw [eq']
  simp [f]

theorem eps_le (rs : goalRate n p ≤ 1) : eps n p ≤ 1 := by
  by_contra! h
  rw [←rate_eq] at rs
  exact (not_lt.mpr rs) (one_lt_pow₀ h (by decide : (4:ℕ) ≠ 0))

include mn mom
theorem cov_delta (j k : Fin p) :
    |delta P n (.cov j k)| ≤ goalRate n p * (4*M) := by
  obtain ⟨e,h,f⟩ := two_label j k
  refine le_trans (le_of_eq (congrArg abs (delta_eq (s:=.cov j k) h.ge
    (show deg e ≤ 4 by omega) (c:=-(mu n p^2)*(n*correl P j k)) ?_))) (cov_bias mn mom n h j k f)
  intro y
  simp only [Slot.increment,v2,gram,atom,h,f,clip,trim,←mul_sum]
  ring

theorem delta_bound (rs : goalRate n p ≤ 1) (s : Slot p) :
    |delta P n s| ≤ eps n p * (1+4*M) := by
  cases s with
  | cov j k =>
    refine (cov_delta mn mom j k).trans ?_
    rw [←rate_eq]
    exact mul_le_mul (pow_le_of_le_one eps_pos.le (eps_le rs) (by decide))
      (by linarith) (by positivity) eps_pos.le
  | third j k l =>
    obtain ⟨e,h,f⟩ := three_label j k l
    have a : 3 ≤ deg e := h.ge
    have b : deg e ≤ 4 := by omega
    rw [delta_eq (s:=.third j k l) (e:=e) (by omega) b (c:=0) ?_,zero_add]
    · exact high_bias mn mom rs a b
    intro y
    rw [zero_add,Slot.increment,v3]
    apply sum_congr rfl
    intro i _
    simp only [atom,h,f,Correction.z,clip,trim]
    ring
  | fourth j k l m =>
    obtain ⟨e,h,f⟩ := four_label j k l m
    rw [delta_eq (s:=.fourth j k l m) (e:=e) (by omega) h.le (c:=0) ?_,zero_add]
    · exact high_bias mn mom rs (e:=e) (by omega) h.le
    intro y
    rw [zero_add,Slot.increment,v4]
    apply sum_congr rfl
    intro i _
    simp only [atom,h,f,Correction.z,clip,trim]
    ring

theorem delta_four (rs : goalRate n p ≤ 1) (s : Slot p) :
    (delta P n s)^4 ≤ (1+4*M)^4 * goalRate n p := by
  have a := pow_le_pow_left₀ (abs_nonneg _) (delta_bound mn mom rs s) 4
  rwa [Even.pow_abs (by decide : Even 4),mul_pow,rate_eq,mul_comm] at a

end Observed
end Cubic
end Osc
end HD44.Six
