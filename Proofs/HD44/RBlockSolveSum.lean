import HD44.RBlockSolveJet
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open Steps Tilt.Jet Tilt.Jet.Score
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {p : ℕ} {I : Finset (Fin p)} {A B R : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {vs : List V} {v : V → Vec p} {w : Vec p}
variable {G : Fin p → Fin p → ℝ} {H : V → Fin p → Fin p → ℝ}

namespace Solve

theorem entry (sh : ContDiffAt ℝ ∞ H x) (i j : Fin p) :
    ContDiffAt ℝ ∞ (fun u => H u i j) x :=
  contDiffAt_pi.mp (contDiffAt_pi.mp sh i) j

theorem smooth (sv : ContDiffAt ℝ ∞ v x) (sh : ContDiffAt ℝ ∞ H x)
    (I : Finset (Fin p)) (w : Vec p) :
    ContDiffAt ℝ ∞ (fun u => ∑ i ∈ I, ∑ j ∈ I, w i * H u i j * v u j) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (contDiffAt_const.mul (entry sh i j)).mul (contDiffAt_pi.mp sv j)

/-- In a product with a factor vanishing at the base point, only strictly
lower-order derivatives of the other factor can contribute. -/
theorem prod (len : vs.length ≤ 4) (sv : ContDiffAt ℝ ∞ v x) (sh : ContDiffAt ℝ ∞ H x)
    (hz : H x = 0) (bp : 0 ≤ B) (ap : 0 ≤ A)
    (bh : ∀ us : List V, us.Sublist vs → ∀ i ∈ I, ∀ j ∈ I, |jet us (fun u => H u i j) x| ≤ B)
    (bv : ∀ us : List V, us.Sublist vs → us.length < vs.length →
       ∀ j ∈ I, |jet us (fun u => v u j) x| ≤ A)
    (i : Fin p) (hi : i ∈ I) (j : Fin p) (hj : j ∈ I) :
    |jet vs (fun u => H u i j * v u j) x| ≤ 16 * (B*A) := by
  refine (Solve.split (f:=fun u => H u i j) (g:=fun u => v u j)
    (entry sh i j) (contDiffAt_pi.mp sv j) (A:=B*A) ?_).trans ?_
  · intro us ws l r h
    by_cases t : us = []
    · subst us;simpa [jet,hz] using (mul_nonneg bp ap)
    rw [abs_mul]
    have := List.length_pos_of_ne_nil t
    exact mul_le_mul (bh us l i hi j hj) (bv ws r (by omega) j hj) (abs_nonneg _) bp
  · exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) len).trans_eq (by norm_num))
      (mul_nonneg bp ap)

theorem contraction (len : vs.length ≤ 4) (sv : ContDiffAt ℝ ∞ v x) (sh : ContDiffAt ℝ ∞ H x)
    (hz : H x = 0) (bp : 0 ≤ B) (rp : 0 ≤ R) (ap : 0 ≤ A)
    (bw : ∀ i ∈ I, |w i| ≤ R)
    (bh : ∀ us : List V, us.Sublist vs → ∀ i ∈ I, ∀ j ∈ I, |jet us (fun u => H u i j) x| ≤ B)
    (bv : ∀ us : List V, us.Sublist vs → us.length < vs.length →
       ∀ j ∈ I, |jet us (fun u => v u j) x| ≤ A) :
    |jet vs (fun u => ∑ i ∈ I, ∑ j ∈ I, w i * H u i j * v u j) x|
      ≤ I.card * (I.card * (R * (16 * (B*A)))) := by
  have sm (i j : Fin p) : ContDiffAt ℝ ∞ (fun u => w i * H u i j * v u j) x :=
    (contDiffAt_const.mul (entry sh i j)).mul (contDiffAt_pi.mp sv j)
  refine finite I (fun i u => ∑ j ∈ I, w i * H u i j * v u j)
    (fun i _ => ContDiffAt.sum fun j _ => sm i j) ?_
  intro i hi
  refine finite I (fun j u => w i * H u i j * v u j) (fun j _ => sm i j) ?_
  intro j hj
  simp only [mul_assoc (w i)]
  rw [scalar (w i) (f:=fun u => H u i j * v u j)
    ((entry sh i j).mul (contDiffAt_pi.mp sv j)),abs_mul]
  exact mul_le_mul (bw i hi) (prod len sv sh hz bp ap bh bv i hi j hj) (abs_nonneg _) rp

end Solve

end HD44.Six.Counts.SparseRank.TrialPoly
