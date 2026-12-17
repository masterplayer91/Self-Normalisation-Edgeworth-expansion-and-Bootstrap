import PaperVerified

noncomputable section
namespace SelfNormalized.GrowingMarkResponse
open Real Filter Set ProbabilityTheory CriticalProducts ScalarEdgeworth
open scoped Topology

/-- Boundary obtained by conditioning on one marked entry, in units of the
Euclidean norm of the unmarked entries. -/
def boundary (x v : ℝ) := x * sqrt (1 + v^2) - v

theorem threshold_shift (x v : ℕ → ℝ) {a : ℝ}
    (hx : Tendsto x atTop atTop) (hv : Tendsto (fun n => x n * v n) atTop (𝓝 a)) :
    Tendsto (fun n => x n * (boundary (x n) (v n) - x n)) atTop (𝓝 (a^2/2-a)) := by
  have vi := hv.mul (tendsto_inv_atTop_zero.comp hx)
  have vz : Tendsto v atTop (𝓝 0) := by
    rw [mul_zero] at vi
    apply vi.congr'
    filter_upwards [hx.eventually_gt_atTop 0] with n hn
    change x n*v n*(x n)⁻¹=_
    field_simp
  have root := ((tendsto_const_nhds (x:=1)).add (vz.pow 2)).sqrt
  simp only [zero_pow (by decide : 2≠0),add_zero,sqrt_one] at root
  have rat := ((hv.pow 2).div (root.add_const 1) (by norm_num : (1:ℝ)+1≠0)).sub hv
  norm_num only [one_add_one_eq_two] at rat
  apply rat.congr'
  filter_upwards with n
  dsimp [boundary]
  have sp : 0 < sqrt (1+(v n)^2)+1 := by positivity
  have sq := sq_sqrt (show 0 ≤ 1+(v n)^2 by positivity)
  field_simp [sp.ne']
  nlinarith only [congrArg (fun z:ℝ => (x n)^2*z) sq]

/-- The normal tail ratio at two diverging thresholds a reciprocal-threshold
distance apart. Both tails are evaluated under the Gaussian probability law. -/
theorem shifted_mills (x t : ℕ → ℝ) {d : ℝ}
    (hx : Tendsto x atTop atTop)
    (hd : Tendsto (fun n => x n*(t n-x n)) atTop (𝓝 d)) :
    Tendsto (fun n => survival (gaussianReal 0 1) (t n) /
      survival (gaussianReal 0 1) (x n)) atTop (𝓝 (exp (-d))) := by
  have dt : Tendsto (fun n => t n-x n) atTop (𝓝 0) := by
    have h := hd.mul (tendsto_inv_atTop_zero.comp hx)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hx.eventually_gt_atTop 0] with n hn
    change x n*(t n-x n)*(x n)⁻¹=_
    field_simp
  have ht : Tendsto t atTop atTop := by
    have h := hx.atTop_add dt
    exact h.congr (fun n => by ring)
  have rt : Tendsto (fun n => x n/t n) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (dt.div_atTop ht)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    change 1-(t n-x n)/t n=_
    field_simp <;> ring
  have de := hd.neg.sub ((dt.pow 2).div_const 2)
  simp only [zero_pow (by decide : 2≠0),zero_div,sub_zero] at de
  have de' : Tendsto (fun n => -(t n)^2/2 - (-(x n)^2/2)) atTop (𝓝 (-d)) :=
    de.congr (fun n => by ring)
  have z := ((gaussian_mills.comp hx).div (gaussian_mills.comp ht) (by norm_num)).mul
    (((Real.continuous_exp.tendsto _).comp de').mul rt)
  simp only [div_one,one_mul,mul_one] at z
  apply z.congr'
  filter_upwards [hx.eventually_gt_atTop 0,ht.eventually_gt_atTop 0] with n xp tp
  simp only [Pi.div_apply,Function.comp_apply]
  rw [density_closed,density_closed,exp_sub]
  have h1 := gaussian_survival_pos (x n)
  have h2 := gaussian_survival_pos (t n)
  have hp : 0<sqrt (2*π) := by positivity
  field_simp [hp.ne',xp.ne',tp.ne',(exp_pos _).ne',h1.ne',h2.ne'] <;> ring

theorem marked_normal_tail (x v : ℕ → ℝ) {a : ℝ}
    (hx : Tendsto x atTop atTop) (hv : Tendsto (fun n => x n*v n) atTop (𝓝 a)) :
    Tendsto (fun n => survival (gaussianReal 0 1) (boundary (x n) (v n)) /
      survival (gaussianReal 0 1) (x n)) atTop (𝓝 (exp (a-a^2/2))) := by
  simpa only [neg_sub] using shifted_mills x _ hx (threshold_shift x v hx hv)
/-- Replace the normal reference by the genuine self-normalized Gaussian
column at a moving threshold. The approximation here is relative to the tail. -/
theorem raw_tail_ratio (m : ℕ → ℕ) (t : ℕ → ℝ)
    (hm : Tendsto m atTop atTop)
    (hsmall : Tendsto (fun n => (1+(t n)^4)/(m n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (1-PositiveScalar.rawCdf (m n) (t n)) /
      survival (gaussianReal 0 1) (t n)) atTop (𝓝 1) := by
  have mr : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have upper := hsmall.const_mul (200*PositiveScalar.shapeConstant)
  rw [mul_zero] at upper
  rw [Metric.tendsto_nhds] at upper ⊢
  intro ε ep
  filter_upwards [upper ε ep,mr.eventually_ge_atTop 6,
    mr.eventually_ge_atTop (16*PositiveScalar.shapeConstant)] with n u h6 h16
  have bound := PositiveScalar.gaussian_selfroot_relative h6 h16 (t n)
  have pos := gaussian_survival_pos (t n)
  change 0 < 1-gaussianCdf (t n) at pos
  rw [Real.dist_eq] at u ⊢
  change |(1-PositiveScalar.rawCdf (m n) (t n))/(1-gaussianCdf (t n))-1| < ε
  have hn : 0<(m n:ℝ) := by linarith
  have k : 0 ≤ 200*PositiveScalar.shapeConstant := by unfold PositiveScalar.shapeConstant;positivity
  rw [div_sub_one pos.ne',abs_div,abs_of_pos pos,div_lt_iff₀ pos]
  rw [show 1-PositiveScalar.rawCdf (m n) (t n)-(1-gaussianCdf (t n)) =
    -(PositiveScalar.rawCdf (m n) (t n)-gaussianCdf (t n)) by ring,abs_neg]
  apply bound.trans_lt
  have non : 0 ≤ 1+(t n)^4 := by positivity
  have up := mul_le_mul_of_nonneg_left (min_le_right (gaussianCdf (t n)) (1-gaussianCdf (t n))) non
  have v := mul_le_mul_of_nonneg_left up (div_nonneg k hn.le)
  apply v.trans_lt
  rw [sub_zero,abs_of_nonneg (mul_nonneg k (div_nonneg non hn.le))] at u
  calc _ = (200*PositiveScalar.shapeConstant*((1+(t n)^4)/(m n:ℝ)))*(1-gaussianCdf (t n)) := by ring
       _ < _ := mul_lt_mul_of_pos_right u pos

theorem marked_self_normalized_tail (x v : ℕ → ℝ) (m : ℕ → ℕ) {a : ℝ}
    (hx : Tendsto x atTop atTop) (hv : Tendsto (fun n => x n*v n) atTop (𝓝 a))
    (hm : Tendsto m atTop atTop)
    (hs : Tendsto (fun n => (1+(boundary (x n) (v n))^4)/(m n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (1-PositiveScalar.rawCdf (m n) (boundary (x n) (v n))) /
      survival (gaussianReal 0 1) (x n)) atTop (𝓝 (exp (a-a^2/2))) := by
  have h := (raw_tail_ratio m _ hm hs).mul (marked_normal_tail x v hx hv)
  rw [one_mul] at h
  apply h.congr
  intro n
  exact div_mul_div_cancel₀ (gaussian_survival_pos _).ne'
/-- The actual Gaussian-column tail at the two reciprocal-threshold
shifts, mixed with a fair sign, gives the response used by the moment separator. -/
theorem fair_mark_limit (x v : ℕ → ℝ) (m : ℕ → ℕ) {a : ℝ}
    (hx : Tendsto x atTop atTop) (hv : Tendsto (fun n => x n*v n) atTop (𝓝 a))
    (hm : Tendsto m atTop atTop)
    (hs : ∀ e ∈ ({-1,1}:Set ℝ), Tendsto (fun n =>
      (1+(boundary (x n) (e*v n))^4)/(m n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      ((1-PositiveScalar.rawCdf (m n) (boundary (x n) (v n)))+
       (1-PositiveScalar.rawCdf (m n) (boundary (x n) (-(v n))))) /
      (2*survival (gaussianReal 0 1) (x n))) atTop (𝓝 (SharpSeparation.growingResponse a)) := by
  have pos := marked_self_normalized_tail x v m hx hv hm (by simpa using hs 1 (by simp))
  have neg := marked_self_normalized_tail x (fun n => -(v n)) m hx
    (a := -a) (by simpa only [mul_neg] using hv.neg) hm (by simpa using hs (-1) (by simp))
  have h := (pos.add neg).div_const 2
  have id : (exp (a-a^2/2)+exp (-a-(-a)^2/2))/2 = SharpSeparation.growingResponse a := by
    unfold SharpSeparation.growingResponse
    rw [cosh_eq, mul_div_assoc', mul_add, ←exp_add, ←exp_add]
    congr 2 <;> congr 1 <;> ring
  rw [id] at h
  apply h.congr
  intro n
  dsimp
  ring
end SelfNormalized.GrowingMarkResponse
#print axioms SelfNormalized.GrowingMarkResponse.marked_normal_tail
#print axioms SelfNormalized.GrowingMarkResponse.marked_self_normalized_tail
#print axioms SelfNormalized.GrowingMarkResponse.fair_mark_limit
