import RelativeCost
import SampleEndpoint

noncomputable section
namespace SelfNormalized.CutProjection
open Real Filter
open scoped Topology BigOperators
open SelfNormalized.ProjectedSandwich SelfNormalized.Specification SelfNormalized.RowCoefficient SelfNormalized.GrowingGaussian SelfNormalized.CoarseSample

/-- The moment bound controls the sample-size floor throughout the uniform Gaussian-scale
and the longer zero-skewness regime. -/
theorem sample_size_scales {q:ℝ} (hq:2<q) :
    ∀ᶠ D:ℝ in atTop,∀ {n p:ℕ},0<n→0<p→tailScale n p q≤exp (1-D) →
      D≤(1+q)*log n ∧ D^2≤(n:ℝ) ∧ 1≤log (n:ℝ) := by
  let c:=1+q
  have cp:0<c:=by dsimp [c];linarith
  have small:∀ᶠ u:ℝ in atTop, (c*log u)^2≤u ∧ 1≤log u :=by
    have little:=(Real.isLittleO_pow_log_id_atTop (n:=2)).bound (show 0<(c^2)⁻¹ by positivity)
    filter_upwards [little,eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1] with n ln nn lg
    have lb:(log n)^2≤(c^2)⁻¹*n:=by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log n)),id_eq,abs_of_nonneg (zero_le_one.trans nn)] using ln
    refine ⟨?_,lg⟩;rw [mul_pow];apply (mul_le_mul_of_nonneg_left lb (sq_nonneg c)).trans_eq
    rw [←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  filter_upwards [uniform_sample_threshold hq small,eventually_ge_atTop (1:ℝ)] with D sz d
  intro n p hn hp b
  obtain ⟨sq,ln⟩:=sz hn hp b
  have rel:=log_sample_size hn hp hq b
  have le:D≤c*log n:=by dsimp [c];nlinarith only [rel,ln,mul_nonneg (show 0≤q by linarith) (zero_le_one.trans ln)]
  exact ⟨le,(pow_le_pow_left₀ (zero_le_one.trans d) le 2).trans sq,ln⟩

/-- Full requested dimension range for the projected physical bandwidth and desmoothing error.
No numerical scale or analytic estimate is left as a premise. The cutoff in n is absorbed
using the marginal moment scale, and the leading dimension base is fixed before C,T,P,L,M. -/
theorem population_projected_cost {κ K c:ℝ} (hk:0<κ) (hK:0<K) (hc:0<c):
    ∃ Z:ℝ,1≤Z ∧ ∀(s:ℕ) {q M A T P L:ℝ},1≤s → 2<q → 0≤M → 1≤A → 1≤T → 0<P → 0<L →
      ∀ᶠ D:ℝ in atTop,∀{n p k:ℕ},0<n→0<p→0<k→(k:ℝ)≤A*D →
      tailScale n p q ≤exp (1-D) → ((wScale n p)^s≤exp (1-D) ∨ q≤4) →
      let σ:=exp (-(c*n/(8*(k:ℝ))))
      let w:=exp (-(c*n/(16*(k:ℝ))))
      D^2≤(n:ℝ) ∧ projectedRelativeCost k n (physicalCap L D) κ K (sampleHeight M p D) w σ c D
        (exp (-(P+4)*D)) T≤Z^k*exp (-P*D) := by
  obtain ⟨Z,z1,paid⟩:=paid_relative_cost hk hK hc
  refine ⟨Z,z1,?_⟩
  intro s q M A T P L ss hq hM a1 t1 pp lp
  let η:=endpointDecay M
  have ηp:0<η:=endpointDecay_pos hM
  let A':=A+(1+q)+(4/η+2)
  have a1':A≤A':=by dsimp [A'];linarith [show 0≤4/η by positivity]
  have c1:1+q≤A':=by dsimp [A'];linarith [show 0≤4/η by positivity]
  have hc₁:4/η+2≤A':=by dsimp [A'];linarith
  obtain ⟨n₀,threshold⟩:=paid (a1.trans a1') t1 pp
  filter_upwards [uniform_sample_threshold hq (eventually_ge_atTop n₀),threshold,sample_size_scales hq,
    capEventually lp (le_refl (1:ℝ)) 0,eventually_ge_atTop (1:ℝ)] with D floor cost sc cap d1
  intro n p k hn hp kn kd tail mode σ w
  have sn:=sc hn hp tail
  have nn:1≤(n:ℝ):=by exact_mod_cast hn
  have n1:1≤sqrt (n:ℝ):=by simpa only [sqrt_one] using sqrt_le_sqrt nn
  have ds: D≤sqrt (n:ℝ):=(le_sqrt (by linarith only [d1]) (zero_le_one.trans nn)).mpr sn.2.1
  have e1:exp (1-D)≤1:=exp_le_one_iff.mpr (by linarith)
  have ereg:(wScale n p)^s≤1 ∨ q≤4:=mode.imp (fun ww=>ww.trans e1) id
  have dim:=dimension_budget hn hp ss hq (tail.trans e1) ereg
  let h:=sampleHeight M p D
  have el:1≤ell p:=by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have hh:h^2=(ell p+D)/η := by dsimp [h,sampleHeight,η];rw [sq_sqrt (div_nonneg (by linarith) ηp.le)]
  have hp0:0≤h:=sqrt_nonneg _
  have aH:(h+1)^2≤A'*sqrt (n:ℝ):=by
    have r:(ell p+D)/η≤(2*sqrt n)/η:=div_le_div_of_nonneg_right (by linarith only [dim,ds]) ηp.le
    calc _≤2*h^2+2:=by nlinarith only [sq_nonneg (h-1)]
         _≤2*(2*sqrt n/η)+2*sqrt n:=by rw [hh];linarith only [r,n1]
         _=(4/η+2)*sqrt n:=by ring
         _≤_:=mul_le_mul_of_nonneg_right hc₁ (sqrt_nonneg _)
  have md:((physicalCap L D:ℕ):ℝ)≤A'*D:=cap.2.2.trans (le_mul_of_one_le_left (zero_le_one.trans d1) (a1.trans a1'))
  exact ⟨sn.2.1,cost k n (physicalCap L D) (floor hn hp tail) kn hp0 (kd.trans (mul_le_mul_of_nonneg_right a1' (zero_le_one.trans d1))) md
     (sn.1.trans (mul_le_mul_of_nonneg_right c1 (zero_le_one.trans sn.2.2))) aH sn.2.1⟩
end SelfNormalized.CutProjection
