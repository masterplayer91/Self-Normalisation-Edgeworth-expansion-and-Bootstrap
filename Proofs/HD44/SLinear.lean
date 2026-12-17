import HD44.SSolve
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly.Ten
open OrdinaryWildThreeHalves (Vec)
open Steps Tilt.Jet Tilt.Jet.Score
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {p : ℕ} {I : Finset (Fin p)} {A B R : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {vs : List V} {v : V → Vec p} {w : Vec p}
variable {G : Fin p → Fin p → ℝ} {H : V → Fin p → Fin p → ℝ}

open HD44.Six.Counts.SparseRank.TrialPoly.Solve (scalar split finite shifted)

variable {m : V → Vec p}

lemma linear_last (n : ℕ) (bp : 1 ≤ B) (rp : 1 ≤ R) :
    (n:ℝ) * (1024 * (B * (Solve.growth B n ^ 9 * R))) ≤ solvePrice B ^ n * R^2 := by
  have gn := zero_le_one.trans (Solve.growth_one B n)
  have bn := zero_le_one.trans bp
  have rn := zero_le_one.trans rp
  have nb : (n:ℝ)*B ≤ ((n:ℝ)*B)^2 := by
    by_cases z : n = 0
    · simp [z]
    have ge : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le ge bp) (by norm_num)
  have s : 1024 * ((n:ℝ)*B) ≤ Solve.growth B n := by unfold Solve.growth; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Solve.absorb B n) (sq_nonneg R))
  calc
    _ = 1024 * ((n:ℝ)*B) * (Solve.growth B n ^ 9 * R) := by ring
    _ ≤ Solve.growth B n * (Solve.growth B n ^ 9 * R^2) :=
      mul_le_mul s (mul_le_mul_of_nonneg_left (le_self_pow₀ rp (by norm_num)) (by positivity))
        (by positivity) gn
    _ = _ := by ring

def affinePrice (B : ℝ) := 2 * solvePrice B
lemma affinePrice_one (bp : 1 ≤ B) : 1 ≤ affinePrice B :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (solvePrice_one bp)

/-- Mixed linear and quadratic exponent, through differential order ten. -/
theorem affine_bound (len : vs.length ≤ 10) (ne : I.Nonempty)
    (sv : ContDiffAt ℝ ∞ v x) (sh : ContDiffAt ℝ ∞ H x) (hz : H x = 0)
    (sm : ContDiffAt ℝ ∞ m x) (mz : m x = 0)
    (eq : ∀ i ∈ I, ∀ᶠ u in 𝓝 x, v u i = w i - ∑ j ∈ I, ∑ k ∈ I, G i j * H u j k * v u k)
    (bp : 1 ≤ B) (rp : 1 ≤ R) (bw : ∀ i ∈ I, |w i| ≤ R)
    (bg : ∀ i ∈ I, ∀ j ∈ I, |G i j| ≤ B)
    (bh : ∀ us : List V, us.Sublist vs → ∀ i ∈ I, ∀ j ∈ I, |jet us (fun u => H u i j) x| ≤ B)
    (bm : ∀ us : List V, us.Sublist vs → ∀ j ∈ I, |jet us (fun u => m u j) x| ≤ B) :
    |jet vs (fun u => (1/2) * (∑ i ∈ I, ∑ j ∈ I, w i * H u i j * v u j) +
      ∑ i ∈ I, m u i * v u i) x| ≤ affinePrice B ^ I.card * R^2 := by
  have bv := Solve.recursive len sv sh hz eq bp rp bw bg bh 9
  have rn := zero_le_one.trans rp
  have bq := solve_bound len sv sh hz eq bp rp bw bg bh
  have s1 (i : Fin p) : ContDiffAt ℝ ∞ (fun u => m u i * v u i) x :=
    (contDiffAt_pi.mp sm i).mul (contDiffAt_pi.mp sv i)
  have bl : |jet vs (fun u => ∑ i ∈ I, m u i * v u i) x| ≤ solvePrice B ^ I.card * R^2 := by
    refine le_trans ?_ (linear_last I.card bp rp)
    refine finite I (fun i u => m u i * v u i) (fun i _ => s1 i) ?_
    intro i hi
    exact Solve.prod (H:=fun u (_ : Fin p) => m u) len sv
      (contDiffAt_pi.mpr fun _ => sm) (by simp [mz];rfl) (zero_le_one.trans bp)
      (mul_nonneg (pow_nonneg (zero_le_one.trans (Solve.growth_one B I.card)) 9) rn)
      (fun us hu _ _ => bm us hu) (fun us hu lu => bv us hu (by omega)) i hi i hi
  erw [jadd (f:=fun u => (1/2) * (∑ i ∈ I, ∑ j ∈ I, w i * H u i j * v u j))
    (g:=fun u => ∑ i ∈ I, m u i * v u i) (contDiffAt_const.mul (Solve.smooth sv sh I w))
      (ContDiffAt.sum fun i _ => s1 i)]
  refine (abs_add_le _ _).trans ((add_le_add bq bl).trans ?_)
  unfold affinePrice
  rw [mul_pow,←two_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num) (Finset.card_pos.mpr ne).ne')
    (pow_nonneg (zero_le_one.trans (solvePrice_one bp)) _)) (sq_nonneg _)

end HD44.Six.Counts.SparseRank.TrialPoly.Ten
