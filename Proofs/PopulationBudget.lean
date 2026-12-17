import FinalBands
import Scales

noncomputable section
namespace SelfNormalized.ProjectedSandwich
open Real Filter
open scoped Topology BigOperators
open SelfNormalized.Specification SelfNormalized.CoefficientTail SelfNormalized.CutProjection

/-- Deterministic comparison of the paper's log reciprocal error with the sample size.
It also transfers uniform-in-n eventual bounds to the small-error regime D→∞. -/
theorem log_sample_size {n p:ℕ} (hn:0<n) (hp:0<p) {q D:ℝ} (hq:2<q)
    (small:tailScale n p q≤exp (1-D)) :
    D≤1+((q-2)/2)*log (n:ℝ) := by
  have nn : 0<(n:ℝ):=by exact_mod_cast hn
  have el : 1≤ell p:=by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have eb:0<ell p:=by linarith
  have z:0<tailScale n p q:=by unfold tailScale;positivity
  have h:=log_le_log z small
  rw [log_exp] at h;unfold tailScale at h;rw [log_div (by positivity) (by positivity),
    log_rpow eb, log_rpow nn] at h
  nlinarith [mul_nonneg (show 0≤q/2 by linarith) (log_nonneg el)]

theorem uniform_sample_threshold {q:ℝ} (hq:2<q) {F:ℝ→Prop} (large:∀ᶠ n in atTop,F n) :
    ∀ᶠ D:ℝ in atTop,∀ {n p:ℕ},0<n→0<p→tailScale n p q≤exp (1-D)→F n := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 large
  let X:=max 1 M
  have xp:0<X:=zero_lt_one.trans_le (le_max_left _ _)
  have hq':0<(q-2)/2:=by linarith
  filter_upwards [eventually_ge_atTop (1+((q-2)/2)*log X)] with D big
  intro n p hn hp small
  have ds:=log_sample_size hn hp hq small
  have nl:log X≤log n:=by nlinarith
  have nn:0<(n:ℝ):=by exact_mod_cast hn
  exact hM n ((le_max_right _ _).trans ((log_le_log_iff xp nn).mp nl))

/-- Both dimension regimes used by the uniform desmoothing argument imply ell(p) ≤√n.
Zero third moments need only q≤4 on this branch. -/
theorem dimension_budget {n p s:ℕ} (hn:0<n) (hp:0<p) (hs:1≤s) {q:ℝ} (hq:2<q)
    (b:tailScale n p q≤1) (regime:(wScale n p)^s≤1 ∨ q≤4) : ell p≤sqrt (n:ℝ) := by
  have n1 : 1≤(n:ℝ):=by exact_mod_cast hn
  have n0:0<(n:ℝ):=by linarith
  have el : 1≤ell p:=by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have ep:0<ell p:=by linarith
  rcases regime with w | qq
  · have w1:wScale n p≤1:=by
      apply le_of_not_gt;intro g
      have := pow_lt_pow_left₀ g (by norm_num : (0:ℝ)≤1) (by omega : s≠0)
      simp only [one_pow] at this;linarith
    dsimp [wScale] at w1
    have ww :=(div_le_one (sqrt_pos.mpr n0)).mp w1
    apply le_trans _ ww
    simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le el (by norm_num : (1:ℝ)≤3/2))
  · rw [tail_ratio hn hp hq] at b
    have den:0<(n:ℝ)^((q-2)/q):=by positivity
    have wb:ell p/(n:ℝ)^((q-2)/q)≤1:=by
      apply le_of_not_gt;intro z
      exact (not_le_of_gt (one_lt_rpow z (by linarith : 0<q/2))) b
    apply (div_le_one den).mp wb |>.trans
    rw [sqrt_eq_rpow]
    apply rpow_le_rpow_of_exponent_le n1
    rw [div_le_iff₀ (show 0<q by linarith)];linarith

end SelfNormalized.ProjectedSandwich
