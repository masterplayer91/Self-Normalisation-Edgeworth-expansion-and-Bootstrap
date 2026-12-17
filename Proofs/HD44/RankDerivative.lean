import HD44.MinorLift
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

abbrev Params (p : ℕ) := Vec p × Vec p

def rankFn (n : ℕ) (D : Rows m p) (u : Params p × ℝ) :=
  cdfAt n (aug D u.1.1 u.1.2) u.2

lemma rank_zero [NeZero p] (D : Rows m p) (u : ℝ) :
    rankFn n D (0,u) = cdfAt n D u := by
  have eq : gram (aug D 0 0) = gram D := by
    funext i j
    simp [aug,extended_gram]
  change partialSum (hits (aug D 0 0) u) _ _ = _
  rw [hits_gram eq]
  rfl

lemma smooth_rank (reg : Regular n D) (sy : safe D) {u : ℝ} (up : 0 < u) :
    ContDiffAt ℝ ∞ (rankFn n D) (0,u) := by
  unfold rankFn cdfAt partialSum layer
  apply ContDiffAt.sum
  intro k hk
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro I hi
  have hi' := (mem_powersetCard.mp hi).2
  obtain ⟨L⟩ := reg I (hi'.le.trans (Nat.le_of_lt_succ (mem_range.mp hk)))
  exact smooth_hit L sy contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd rfl rfl up

variable [NeZero m] [NeZero p] {q η T δ u r α : ℝ}

lemma cdf_mono (n : ℕ) (sy : safe D) : Monotone (cdfAt n D) := by
  intro s t st
  rw [cdfAt,cdfAt,odd_identity sy _ (odd_order n p),odd_identity sy _ (odd_order n p)]
  exact sub_le_sub (cube_mono D sy st) (missed_anti D st _)

lemma cdf_le_cube (n : ℕ) (sy : safe D) (u : ℝ) : cdfAt n D u ≤ cubeRank D u := by
  rw [cdfAt,odd_identity sy _ (odd_order n p), ← (integral_missed D u _).2]
  refine sub_le_self _ (integral_nonneg fun z => ?_)
  unfold remCount
  split <;> positivity

lemma slope_lower (g : Winner.Gate D q η T) (lo : η/4 < cubeRank D u)
    (hi : cubeRank D u ≤ 1-η/4) (dr : HasDerivAt (cdfAt n D) r u) :
    q ≤ Winner.inverseCost η T * r := by
  have ev : ∀ᶠ h : ℝ in 𝓝[<] 0, η/4 < cubeRank D (u+h) := by
    have c : Continuous (fun h : ℝ => cubeRank D (u+h)) :=
      (Winner.continuous_cube g.safeX).comp (continuous_const.add continuous_id)
    exact (c.continuousAt (x := 0)).continuousWithinAt.eventually
      (lt_mem_nhds (by simpa using lo : η/4 < cubeRank D (u+0)))
  refine ge_of_tendsto (dr.tendsto_slope_zero_left.const_mul (Winner.inverseCost η T)) ?_
  filter_upwards [ev,self_mem_nhdsWithin] with h hl hn
  have neg : h < 0 := hn
  have hq := exact_secant_at g (show u+h ≤ u by linarith) hl.le hi n
  simp only [smul_eq_mul, ← div_eq_inv_mul, ← mul_div_assoc]
  rw [le_div_iff_of_neg neg]
  linarith only [hq]

structure Central (n : ℕ) (D : Rows m p) (q η T α : ℝ) : Prop where
  gate : Winner.Gate D q η T
  reg : Regular n D
  interior : q < cut n D q α
  eq : cdfAt n D (cut n D q α) = α
  low : η/4 < cubeRank D (cut n D q α)
  high : cubeRank D (cut n D q α) ≤ 1-η/4

theorem central [NeZero n] (g : Winner.Gate D q η T) (reg : Regular n D)
    (size : δ ≤ η/4) (bound : ∀ s, q ≤ s → |cubeRank D s - cdfAt n D s| ≤ δ)
    (pa : padded η α) : Central n D q η T α := by
  obtain ⟨qs,eq⟩ := cut_of_gate g size bound pa
  have lo : η/4 < cubeRank D (cut n D q α) := by
    linarith only [g.ep,pa.1,eq,cdf_le_cube n g.safeX (cut n D q α)]
  exact ⟨g,reg,g.start lo.le,eq,lo,by
    linarith only [(abs_le.mp (bound _ qs)).2, size, eq, pa.2]⟩

end Tilt

end HD44.Six.Counts.SparseRank
