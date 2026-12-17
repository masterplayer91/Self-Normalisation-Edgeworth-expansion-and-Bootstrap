import Self_Normalized_Bootstrap

noncomputable section
namespace SelfNormalized.ProjectedSandwich
open Real Filter
open scoped Topology BigOperators

/-- Uniform exponential absorption of a factorial and a fixed base to a degree O(D).
Any fixed positive multiple of D² is sufficient, with no loss in the dimension base. -/
theorem factorial_budget {A B η:ℝ} (hA:1≤A) (hB:1≤B) (hη:0<η) :
    ∀ᶠ D:ℝ in atTop, ∀m:ℕ, (m:ℝ)≤A*D →
      B^m*(m.factorial:ℝ) ≤ exp (η*D^2) := by
  have ap:0<A:=by linarith
  have bp:0<B:=by linarith
  have o := Real.isLittleO_log_id_atTop.bound (show 0<η/(2*A) by positivity)
  have o' := eventually_ge_atTop (2*A*(log B+log A)/η)
  filter_upwards [o,o',eventually_ge_atTop (1:ℝ)] with D g q d m hm
  have dp:0<D:=by linarith
  have gl:log D ≤ η/(2*A)*D := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (log_nonneg d),abs_of_pos dp] using g
  have cl:log B+log A ≤ η/(2*A)*D := by
    have qa := (div_le_iff₀ hη).mp q
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0<2*A)]
    linarith
  have f : (m.factorial:ℝ)≤(A*D)^m :=
    (show (m.factorial:ℝ)≤(m:ℝ)^m by exact_mod_cast Nat.factorial_le_pow m).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg m) hm m)
  calc
    _ ≤ B^m*(A*D)^m := mul_le_mul_of_nonneg_left f (pow_nonneg bp.le _)
    _ = exp ((m:ℝ)*(log B+log A+log D)) := by
      rw [←mul_pow,←Real.exp_log (show 0<B*(A*D) by positivity),←Real.exp_nat_mul]
      rw [Real.log_mul bp.ne' (by positivity),Real.log_mul ap.ne' dp.ne'];ring_nf
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have t := add_le_add cl gl
      have al : 0≤log B+log A+log D := by linarith [log_nonneg hB,log_nonneg hA,log_nonneg d]
      calc _ ≤ (A*D)*(log B+log A+log D) := mul_le_mul_of_nonneg_right hm al
           _ ≤ (A*D)*(η/(2*A)*D+η/(2*A)*D) := mul_le_mul_of_nonneg_left t (by positivity)
           _ = _ := by field_simp;ring

/-- The potentially dangerous power of the smoothing bandwidth is exactly 3k.
The Gaussian smoothing leaves a fixed exponential in n after choosing its constant. -/
theorem bandwidth_plateau (k:ℕ) (hk:0<k) (n c:ℝ) :
    let σ:=exp (-(c*n/(8*(k:ℝ))))
    (σ⁻¹)^k*(1/σ^2)^k*exp (-c*n) = exp (-(5*c*n/8)) := by
  intro σ
  have kn:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  dsimp [σ];rw [one_div,←Real.exp_neg,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_neg,←Real.exp_nat_mul,
    ←exp_add,←exp_add];congr 1;field_simp;ring

theorem exact_frequency_cost (k m:ℕ) (hk:0<k) (n c D U V A:ℝ) :
    let σ:=exp (-(c*n/(8*(k:ℝ))))
    let b₁:=(sqrt (2*π))⁻¹^2*sqrt (π/(c/4))
    let b₂:=4*(sqrt (2*π))⁻¹*((sqrt (2*π))⁻¹*sqrt (π/(1/4)))
    frequencyCost k m σ c D n U V A =
      (U+V*degreeCost c m*exp (-(c/4)*D^2))*b₁^k+
       b₂^k*A*(k.factorial:ℝ)*exp (1/4)*exp (-(5*c*n/8)) := by
  intro σ b₁ b₂
  have eqp := bandwidth_plateau k hk n c
  change (σ⁻¹)^k*(1/σ^2)^k*exp (-c*n)=_ at eqp
  unfold frequencyCost
  dsimp only [b₁,b₂]
  rw [←eqp]
  simp only [mul_inv_rev,mul_pow,div_pow,one_pow,one_div]
  ring

end SelfNormalized.ProjectedSandwich
