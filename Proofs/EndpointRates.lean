import EndpointCoupling
/-! Fixed-dimensional scales for Corollary 2.6. The cutoff parameter D is
chosen BEFORE n. In particular D is not a function of log n. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments RowCoefficient CutProjection Filter Real
open scoped BigOperators Topology

theorem ell_pos {p : ℕ} (hp : 0 < p) : 0 < ell p := by
  unfold ell
  linarith [log_nonneg (by exact_mod_cast hp : 1 ≤ (p:ℝ))]

theorem scale_pow {p n s : ℕ} {q : ℝ} (hp : 0 < p) (hn : 0 < n)
    (hi : q ≤ (s+2:ℕ)) :
    (wScale n p)^s ≤ (ell p ^ (3/2:ℝ))^s / (n:ℝ)^((q-2)/2) := by
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have lp := ell_pos hp
  have hd : (n:ℝ)^((q-2)/2) ≤ (sqrt n)^s := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul np.le]
    apply rpow_le_rpow_of_exponent_le n1
    push_cast at hi
    linarith
  unfold wScale
  rw [div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd

theorem small_inputs {s p : ℕ} (hp : 0 < p) {q : ℝ}
    (q2 : 2 < q) (hi : q ≤ (s+2:ℕ)) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ tailScale n p q ≤ exp (1-D) ∧
      (wScale n p)^s ≤ exp (1-D) := by
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^((q-2)/2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < (q-2)/2)).comp tendsto_natCast_atTop_atTop
  have ev (R : ℝ) : ∀ᶠ n : ℕ in atTop, R / (n:ℝ)^((q-2)/2) ≤ exp (1-D) := by
    filter_upwards [grow.eventually_ge_atTop (R / exp (1-D)), eventually_gt_atTop 0] with n h hn
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    rw [mul_comm]
    exact (div_le_iff₀ (exp_pos _)).mp h
  filter_upwards [eventually_gt_atTop 0, ev (ell p ^ (q/2)),
    ev ((ell p ^ (3/2:ℝ))^s)] with n hn h₁ h₂
  exact ⟨hn,h₁,(scale_pow hp hn hi).trans h₂⟩

theorem coupling_rate {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    {q M D : ℝ} (hq : 0 ≤ q) (dp : 0 < D) (P : RowLaw p)
    (hm : momentBound P q M) {B : Set (Vec p)} (rect : isRectangle B) :
    |rectangleMass P n B - rectangleMass (clippedLaw P (D*paperX n p)⁻¹) n B| ≤
      ((p:ℝ)*M*(ell p ^ (q/2)*D^q)) / (n:ℝ)^((q-2)/2) := by
  have lp := ell_pos hp
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have x0 : 0 < paperX n p := by unfold paperX; positivity
  apply (clip_rectangle n P hq (show 0 < (D * paperX n p)⁻¹ by positivity) hm rect).trans_eq
  rw [inv_rpow (mul_nonneg dp.le x0.le), rpow_neg (mul_nonneg dp.le x0.le), inv_inv,
    mul_rpow dp.le x0.le, mul_left_comm (n:ℝ) (D^q), population_tail_identity hn hp q]
  unfold tailScale
  ring

/-- At the endpoint q=s+2 the Taylor budget n^s h^(3s) is exactly
the desired order. Lower fractional orders only decrease the cost. -/
theorem high_difference_budget {s n : ℕ} {q : ℝ} (hn : 0 < n)
    (hi : q ≤ (s+2:ℕ)) {k : ℕ} (sk : s ≤ k) :
    (n:ℝ)^k * ((√(n:ℝ))⁻¹)^(3*k) ≤ 1 / (n:ℝ)^((q-2)/2) := by
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have a : (n:ℝ)^((q-2)/2) ≤ (sqrt n)^k := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul np.le]
    apply rpow_le_rpow_of_exponent_le n1
    push_cast at hi
    linarith [show (s:ℝ) ≤ k by exact_mod_cast sk]
  apply le_trans _ (div_le_div_of_nonneg_left zero_le_one (by positivity) a)
  rw [show 3*k = 2*k+k by omega, inv_pow, pow_add, pow_mul, sq_sqrt np.le]
  exact le_of_eq (by field_simp)

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.coupling_rate
#print axioms SelfNormalized.FixedEndpoint.high_difference_budget
