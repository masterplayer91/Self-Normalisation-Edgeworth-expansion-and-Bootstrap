import HD44.ImplicitBound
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
variable [NeZero p] [NeZero m] [NeZero n] {q η T α : ℝ}

theorem Central.curvature (h : Central n D q η T α) (v w : Params p) :
    q * |jet [v,w] (cutSection n D q α) 0| ≤ Winner.inverseCost η T *
      |jet [(v,0),(w,0)] (rankFn n D) (0,cut n D q α)| := by
  let u := cutSection n D q α
  let F := rankFn n D
  let line := fun x => (x,u x)
  have d : HasFDerivAt line ((ContinuousLinearMap.id ℝ (Params p)).prod (fderiv ℝ u 0)) 0 :=
    (hasFDerivAt_id _).prodMk (h.section_smooth.differentiableAt (by simp)).hasFDerivAt
  have sf : ContDiffAt ℝ ∞ F (line 0) := by
    unfold line u
    rw [cutSection_zero]
    exact smooth_rank h.reg h.gate.safeX (h.gate.qp.trans h.interior)
  have sm := smooth_along sf (v,0)
  have df := (sm.differentiableAt (by simp)).hasFDerivAt.comp 0 d
  have id : along w (horizontal F u v) 0 =
      along (w,0) (along (v,0) F) (0,cut n D q α) := by
    change fderiv ℝ (along (v,0) F ∘ line) 0 w = _
    rw [df.fderiv]
    change fderiv ℝ (along (v,0) F) (0,u 0) (w,along w u 0) = _
    unfold u
    rw [h.section_flat,cutSection_zero]
    rfl
  have z := h.section_bound v [w]
  simp only [Steps.residual,h.section_flat,zero_mul,zero_add] at z
  rw [id] at z
  exact z

theorem Central.level_sensitivity (h : Central n D q η T α) :
    let d := along ((0:Params p),1) (moving n D q) (0,α)
    0 < d ∧ q * d ≤ Winner.inverseCost η T := by
  let G := moving n D q
  let F := rankFn n D
  let line := fun t : ℝ => ((0:Params p), t)
  let u := cut n D q α
  let d := along ((0:Params p),1) G (0,α)
  let b := fderiv ℝ F (0,u) (0,1)
  have dl : HasDerivAt line (0,1) α :=
    (hasDerivAt_const α (0:Params p)).prodMk (hasDerivAt_id' α)
  have dg : HasDerivAt (G ∘ line) d α :=
    (h.smooth_moving.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt α dl
  have dp : HasDerivAt (fun t => ((0:Params p), G (line t))) (0,d) α :=
    (hasDerivAt_const α (0:Params p)).prodMk dg
  have hf := smooth_rank h.reg h.gate.safeX (h.gate.qp.trans h.interior)
  have df : HasFDerivAt F (fderiv ℝ F (0,u)) (0,G (line α)) := by
    unfold G line
    rw [moving_zero]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have dr := df.comp_hasDerivAt α dp
  have eq : ∀ᶠ t in 𝓝 α, F (0,G (line t)) = t :=
    dl.continuousAt.eventually h.smooth_moving.2
  have r := (dr.congr_of_eventuallyEq (f₁ := fun t => t) (EventuallyEq.symm eq)).unique
    (hasDerivAt_id' α)
  rw [show ((0:Params p),d) = d • ((0:Params p),(1:ℝ)) by simp,map_smul,smul_eq_mul] at r
  change d*b = 1 at r
  have pos : 0 < b := h.positive
  have t : 0 < d := pos_of_mul_pos_left (r.symm ▸ zero_lt_one : 0 < d*b) pos.le
  have e := h.slope_price
  rw [vertical,cutSection_zero] at e
  change q ≤ Winner.inverseCost η T * b at e
  refine ⟨t, (mul_le_mul_of_nonneg_right e t.le).trans_eq ?_⟩
  rw [mul_assoc,mul_comm b,r,mul_one]

end Tilt

end HD44.Six.Counts.SparseRank
