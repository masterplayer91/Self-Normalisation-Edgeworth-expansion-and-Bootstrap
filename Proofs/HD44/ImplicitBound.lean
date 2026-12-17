import HD44.ImplicitStep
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

open Steps
variable [NeZero n] [NeZero p] [NeZero m] {q η T α : ℝ}
def cutSection (n : ℕ) (D : Rows m p) (q α : ℝ) (x : Params p) :=
  moving n D q (x,α)

lemma cutSection_zero (n : ℕ) [NeZero n] (D : Rows m p) (q α : ℝ) :
    cutSection n D q α 0 = cut n D q α := moving_zero D _ _

lemma cutSection_even (n : ℕ) [NeZero n] (D : Rows m p) (q α : ℝ) (x : Params p) :
    cutSection n D q α (-x) = cutSection n D q α x := by
  apply cut_gram
  funext i j
  simp [aug,extended_gram]

namespace Central
variable (h : Central n D q η T α)
include h

lemma section_smooth : ContDiffAt ℝ ∞ (cutSection n D q α) 0 := by
  have c : ContDiffAt ℝ ∞ (fun x : Params p => (x,α)) 0 := contDiffAt_id.prodMk contDiffAt_const
  have a := h.smooth_moving.1.comp 0 c
  exact a

lemma section_flat (v : Params p) : along v (cutSection n D q α) 0 = 0 := by
  let u := cutSection n D q α
  have line (w : Params p) : HasDerivAt (fun t : ℝ => u (t • w)) (along w u 0) 0 := by
    have d : HasDerivAt (fun t : ℝ => t • w) w 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const w
    have hu : HasFDerivAt u (fderiv ℝ u 0) ((0:ℝ) • w) := by
      rw [zero_smul]
      exact (h.section_smooth.differentiableAt (by simp)).hasFDerivAt
    exact hu.comp_hasDerivAt 0 d
  have hm := line (-v)
  simp only [smul_neg,u,cutSection_even,along,map_neg] at hm
  have e := (line v).unique hm
  unfold u along at e
  unfold along
  linarith

lemma slope_price : q ≤ Winner.inverseCost η T * vertical (rankFn n D) (cutSection n D q α) 0 := by
  let u := cut n D q α
  have hf := smooth_rank h.reg h.gate.safeX (h.gate.qp.trans h.interior)
  have line : HasDerivAt (fun r : ℝ => ((0:Params p),r)) (0,1) u :=
    (hasDerivAt_const u (0:Params p)).prodMk (hasDerivAt_id' u)
  have dr := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u line
  have eq : rankFn n D ∘ (fun r : ℝ => ((0:Params p),r)) = cdfAt n D := by
    funext r
    exact rank_zero D r
  rw [eq] at dr
  rw [vertical,cutSection_zero]
  exact slope_lower h.gate h.low h.high dr

theorem section_bound (v : Params p) (vs : List (Params p)) :
    let F := rankFn n D
    let u := cutSection n D q α
    q * |jet (v::vs) u 0| ≤ Winner.inverseCost η T *
      |residual (vertical F u) (along v u) (horizontal F u v) vs 0| := by
  let F := rankFn n D
  let u := cutSection n D q α
  have hf : ContDiffAt ℝ ∞ F (0,u 0) := by
    unfold u
    rw [cutSection_zero]
    exact smooth_rank h.reg h.gate.safeX (h.gate.qp.trans h.interior)
  have eq : ∀ᶠ x in 𝓝 (0:Params p), F (x,u x) = α := by
    have c : Continuous (fun x : Params p => (x,α)) := continuous_id.prodMk continuous_const
    exact (c.tendsto 0).eventually h.smooth_moving.2
  have rel := implicit_all hf h.section_smooth eq v vs
  have pos : 0 < vertical F u 0 := by
    unfold u vertical
    rw [cutSection_zero]
    exact h.positive
  have e := congrArg abs (eq_neg_of_add_eq_zero_left rel)
  rw [abs_mul,abs_of_pos pos,abs_neg] at e
  exact (mul_le_mul_of_nonneg_right h.slope_price (abs_nonneg (jet (v::vs) u 0))).trans_eq
    (by rw [mul_assoc,e])
end Central

end Tilt

end HD44.Six.Counts.SparseRank
