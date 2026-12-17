import DeletedGaussianTail

noncomputable section
namespace SelfNormalized.GaussianTailCoefficient
open MeasureTheory Real Filter Set ScalarEdgeworth CriticalProducts DeletedGaussianTail
open scoped Topology BigOperators
def moment (d:ℕ) (x:ℝ) := ∫y in Ioi x,y^d*density y

private theorem decay (d:ℕ) : Tendsto (fun x:ℝ=>x^d*density x) atTop (𝓝 0) := by
  have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0:ℝ)<1/2) (d:ℝ)).tendsto_zero_of_tendsto
    ((Real.tendsto_exp_atBot).comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -((1:ℝ)/2)<0)))
  have v:=h.const_mul ((sqrt (2*π))⁻¹)
  simp only [mul_zero,rpow_natCast] at v
  apply v.congr;intro x;rw [density_closed]
  rw [show -(1/2:ℝ)*x^2= -(x^2)/2 by ring];ring

theorem weight_integrable (d:ℕ) : Integrable (fun x:ℝ=>x^d*density x) := by
  have h:=(integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (s:=(d:ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) d])).const_mul ((sqrt (2*π))⁻¹)
  apply h.congr
  filter_upwards with x
  simp only [Pi.mul_apply,rpow_natCast,density_closed]
  rw [show -(1/2:ℝ)*x^2= -(x^2)/2 by ring];ring

theorem recurrence (d:ℕ) (x:ℝ) : moment (d+2) x =
    x^(d+1)*density x + ((d:ℝ)+1)*moment d x := by
  let f:=fun u:ℝ=> -(u^(d+1)*density u)
  have hd(u:ℝ):HasDerivAt f (u^(d+2)*density u - ((d:ℝ)+1)*(u^d*density u)) u:=by
    convert (((hasDerivAt_id u).pow (d+1)).mul (density_derivative u)).neg using 1
    simp [pow_succ];ring
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=x) (fun u _=>hd u)
    ((weight_integrable (d+2)).sub ((weight_integrable d).const_mul ((d:ℝ)+1))).integrableOn
    (by simpa [f] using (decay (d+1)).neg : Tendsto f atTop (𝓝 0))
  rw [integral_sub (weight_integrable _).integrableOn ((weight_integrable _).const_mul _).integrableOn,
    integral_const_mul] at H
  dsimp [f,moment] at *;linarith

private theorem moment_one (x:ℝ) : moment 1 x=density x:=by
  have hd(u:ℝ):HasDerivAt (fun t=> -density t) (u^1*density u) u:=by simpa using (density_derivative u).neg
  simpa [moment] using integral_Ioi_of_hasDerivAt_of_tendsto' (a:=x) (fun u _=>hd u)
    (weight_integrable 1).integrableOn (by simpa using (decay 0).neg : Tendsto (fun t=> -density t) atTop (𝓝 0))

/-- Each Gaussian tail monomial, normalized by its threshold monomial and
the actual Gaussian survival probability, has limit one. -/
theorem normalized (d:ℕ) : Tendsto (fun x:ℝ=>moment d x/(x^d*Q x)) atTop (𝓝 1) := by
  induction d using Nat.twoStepInduction with
  | zero =>
    apply tendsto_const_nhds.congr
    intro x
    simp [moment,GaussianTailMoment.integral_density_tail,Q,(gaussian_survival_pos x).ne']
  | one =>
    apply gaussian_mills.congr
    intro x;rw [moment_one,pow_one,div_div]
  | more d ih _ =>
    have sm := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).mul (ih.const_mul ((d:ℝ)+1))
    simp only [zero_pow (by decide:2≠0),zero_mul] at sm
    have hh:=gaussian_mills.add sm
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
    rw [recurrence]
    change _ = _/(x^(d+2)*survival (ProbabilityTheory.gaussianReal 0 1) x)
    unfold Q
    field_simp [xp.ne',(gaussian_survival_pos x).ne',pow_succ]
    ring
end SelfNormalized.GaussianTailCoefficient
#print axioms SelfNormalized.GaussianTailCoefficient.normalized
