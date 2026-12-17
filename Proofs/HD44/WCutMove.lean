import HD44.SecondCut
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
open Steps
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p] [NeZero m] {D : Rows m p}
variable {q η T a t H : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cut_velocity (h : Central n D q η T a) :
    ∃ d : ℝ, HasDerivAt (cut n D q) d a ∧ 0 < d ∧ q*d ≤ Winner.inverseCost η T := by
  let line := fun r : ℝ => ((0:Params p),r)
  have dl : HasDerivAt line (0,1) a :=
    (hasDerivAt_const a (0:Params p)).prodMk (hasDerivAt_id' a)
  refine ⟨_,?_,h.level_sensitivity⟩
  have dg := (h.smooth_moving.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a dl
  have eq : moving n D q ∘ line = cut n D q := by
    funext r
    exact moving_zero D q r
  rw [eq] at dg
  exact dg

theorem cut_chain (h : Central n D q η T a) {f : E × ℝ → ℝ} {x : E}
    (sm : ContDiffAt ℝ ∞ f (x,cut n D q a))
    (bd : |along (0,q⁻¹) f (x,cut n D q a)| ≤ H) :
    ∃ d : ℝ, HasDerivAt (fun r => f (x,cut n D q r)) d a ∧
      |d| ≤ Winner.inverseCost η T * H := by
  obtain ⟨v,hv,vp,vu⟩ := cut_velocity h
  have dv := (hasDerivAt_const a x).prodMk hv
  refine ⟨_,(sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a dv,?_⟩
  have e : ((0:E),v) = (q*v) • ((0:E),q⁻¹) := by
    ext <;> simp [mul_right_comm q v, h.gate.qp.ne']
  rw [e,map_smul,smul_eq_mul,abs_mul,abs_of_pos (mul_pos h.gate.qp vp)]
  exact mul_le_mul vu bd (abs_nonneg _) ((mul_pos h.gate.qp vp).le.trans vu)

/-- The scaled vertical derivative controls variation over the entire
padded interval of levels, including both endpoints. -/
theorem cut_move (h : ∀ r, padded η r → Central n D q η T r)
    (pa : padded η a) (pt : padded η t) {f : E × ℝ → ℝ} {x : E}
    (sm : ∀ r, padded η r → ContDiffAt ℝ ∞ f (x,cut n D q r))
    (bd : ∀ r, padded η r → |along (0,q⁻¹) f (x,cut n D q r)| ≤ H) :
    |f (x,cut n D q t)-f (x,cut n D q a)| ≤ Winner.inverseCost η T * H * |t-a| := by
  let U := Set.Icc (η/2) (1-η/2)
  let g := fun r => f (x,cut n D q r)
  have v (r : ℝ) (hr : r ∈ U) :
      HasDerivWithinAt g (deriv g r) U r ∧ ‖deriv g r‖ ≤ Winner.inverseCost η T * H := by
    obtain ⟨d,hg,up⟩ := cut_chain (h r hr) (sm r hr) (bd r hr)
    change HasDerivAt g d r at hg
    rw [hg.deriv,Real.norm_eq_abs]
    exact ⟨hg.hasDerivWithinAt,up⟩
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (v u hu).1) (fun u hu => (v u hu).2) (convex_Icc _ _)
    (show a ∈ U from pa) (show t ∈ U from pt)

end HD44.Six.Counts.SparseRank.Tilt.Jet
