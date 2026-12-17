import HD44.CrossingInverse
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

variable [NeZero p] [NeZero m] {q η T α : ℝ}

def moving (n : ℕ) (D : Rows m p) (q : ℝ) (v : Params p × ℝ) :=
  cut n (aug D v.1.1 v.1.2) q v.2

namespace Central
variable (h : Central n D q η T α)
include h

theorem positive :
    0 < fderiv ℝ (rankFn n D) (0,cut n D q α) (0,1) := by
  let u := cut n D q α
  have hf := smooth_rank h.reg h.gate.safeX (h.gate.qp.trans h.interior)
  have line : HasDerivAt (fun r : ℝ => ((0:Params p),r)) (0,1) u :=
    (hasDerivAt_const u (0:Params p)).prodMk (hasDerivAt_id' u)
  have dr := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u line
  have eq : rankFn n D ∘ (fun r : ℝ => ((0:Params p),r)) = cdfAt n D := by
    funext r
    exact rank_zero D r
  rw [eq] at dr
  have lower := slope_lower h.gate h.low h.high dr
  exact pos_of_mul_pos_right (h.gate.qp.trans_le lower)
    (Winner.inv_pos h.gate.ep h.gate.tp).le

theorem smooth_moving :
    ContDiffAt ℝ ∞ (moving n D q) (0,α) ∧
    ∀ᶠ y in 𝓝 ((0:Params p),α), rankFn n D (y.1,moving n D q y) = y.2 := by
  let u := cut n D q α
  have hf := smooth_rank h.reg h.gate.safeX (h.gate.qp.trans h.interior)
  obtain ⟨g,hg,sm,ri,li⟩ := local_graph hf h.positive.ne'
  rw [rank_zero,h.eq] at hg sm ri
  have low : ∀ᶠ y in 𝓝 ((0:Params p),α), q < (g y).2 :=
    sm.continuousAt.snd.eventually (lt_mem_nhds (by dsimp only;rw [hg];exact h.interior))
  have nbh : ∀ᶠ y in 𝓝 ((0:Params p),α),
      ∀ᶠ z in 𝓝 (g y), g (Graph (rankFn n D) z) = z := by
    have hh : ∀ᶠ z in 𝓝 (g (0,α)), g (Graph (rankFn n D) z) = z := by rw [hg]; exact li
    exact sm.continuousAt.eventually hh.eventually_nhds
  have sol : ∀ᶠ y in 𝓝 ((0:Params p),α),
      moving n D q y = (g y).2 ∧ rankFn n D (y.1,(g y).2) = y.2 := by
    filter_upwards [low,ri,nbh] with y hy he hn
    have fst := congrArg Prod.fst he
    change (g y).1 = y.1 at fst
    have pair_eq : (y.1,(g y).2) = g y := by rw [← fst]
    have e : rankFn n D (y.1,(g y).2) = y.2 := by
      rw [pair_eq]
      exact congrArg Prod.snd he
    refine ⟨?_, e⟩
    have sy : safe (aug D y.1.1 y.1.2) := fun j => (aug_pos h.gate.safeX _ _ j).ne'
    refine rational_cut sy hy e ?_
    have cv : ContinuousAt (fun r : ℝ => (y.1,r)) (g y).2 :=
      continuousAt_const.prodMk_nhds continuousAt_id
    rw [← pair_eq] at hn
    filter_upwards [cv.eventually hn] with t ht
    intro et
    have v : Graph (rankFn n D) (y.1,t) = y := Prod.ext rfl et
    change g (Graph (rankFn n D) (y.1,t)) = (y.1,t) at ht
    rw [v] at ht
    exact (congrArg Prod.snd ht).symm
  refine ⟨sm.snd.congr_of_eventuallyEq (sol.mono fun _ h => h.1),?_⟩
  filter_upwards [sol] with y hy
  rw [hy.1]
  exact hy.2
end Central

end Tilt

end HD44.Six.Counts.SparseRank
