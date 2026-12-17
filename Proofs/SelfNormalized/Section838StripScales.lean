import SelfNormalized.Section838StripTotal
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 850000
variable [NeZero n] [NeZero p]

/-- Exact normalization of the leave-one-out contribution. -/
theorem tail_rate (P : ProbabilityMeasure (Vec p)) (rp : 0 < r) (s : ℝ) :
    M/(r*√n/√(logSize n p))^4 * tailSum P n s =
      M/r^4 * (tailSum P n s / ((n:ℝ)*logSize n p)) * (logSize n p^3/n) := by
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_pow,mul_pow,show (√n)^4=(n:ℝ)^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt np.le],
      show (√(logSize n p))^4=logSize n p^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt dp.le]]
  field_simp [np.ne',dp.ne',rp.ne']
  <;> ring

/-- Deterministic price per scalar concentration coefficient. The floor
δ = D²/n is allowed, and the price is at most constant times D³/(qn).
Here q is 1+√(2 log p). -/
theorem scalar_rate {T β V : ℝ} (ln : 0 ≤ L₀)
    (sl : |s| ≤ L₀*√(logSize n p))
    (cap : densityScale p*(2*β)+(rate n p)^2 ≤ T*(logSize n p^3/n)) :
    let D := logSize n p
    let q := densityScale p
    q * (5*β+2*(|s|+1/q+1)*(V*(D/n))+D^2/n) ≤
      (5/2*T+6*(L₀+2)*|V| +3)*(D^3/n) := by
  intro D q
  have dp : 1 ≤ D := logSize_ge_one n p
  have dn := zero_lt_one.trans_le dp
  have np := Nat.cast_nonneg (α:=ℝ) n
  have sn : 1 ≤ √D := by simpa using sqrt_le_sqrt dp
  have q1 : 1 ≤ q := le_add_of_nonneg_right (sqrt_nonneg _)
  have qp := zero_lt_one.trans_le q1
  have qs : q ≤ 3*√D := densityScale_bound (n:=n) (le_rfl)
  have a : |s|+1/q+1 ≤ (L₀+2)*√D := by
    linarith only [sl,sn,(div_le_one qp).mpr q1]
  have c : q*(|s|+1/q+1) ≤ 3*(L₀+2)*D := by
    refine (mul_le_mul qs a (by positivity) (by positivity)).trans_eq ?_
    calc 3*√D*((L₀+2)*√D) = 3*(L₀+2)*(√D)^2 := by ring
         _ = _ := by rw [sq_sqrt dn.le]
  have d2 : D^2/n ≤ D^3/n := div_le_div_of_nonneg_right
    (pow_le_pow_right₀ dp (by decide : 2 ≤ 3)) np
  have b₁ : q*(5*β) ≤ 5/2*T*(D^3/n) := by
    have bd : q*(2*β) ≤ T*(D^3/n) := (le_add_of_nonneg_right (sq_nonneg _)).trans cap
    linarith only [bd]
  have b₂ : q*(2*(|s|+1/q+1)*(V*(D/n))) ≤ 6*(L₀+2)*|V| *(D^3/n) := by
    have raw := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_abs_self V) (by positivity : 0 ≤ q*(2*(|s|+1/q+1)))).trans
        (mul_le_mul_of_nonneg_right (by linarith only [c] : q*(2*(|s|+1/q+1)) ≤ 6*(L₀+2)*D)
          (abs_nonneg V))) (show 0 ≤ D/(n:ℝ) by positivity)
    calc q*(2*(|s|+1/q+1)*(V*(D/n))) = ((q*(2*(|s|+1/q+1)))*V)*(D/n) := by ring
         _ ≤ 6*(L₀+2)*D*|V| *(D/n) := raw
         _ = 6*(L₀+2)*|V| *(D^2/n) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left d2 (by positivity)
  have b₃ : q*(D^2/n) ≤ 3*(D^3/n) := by
    have d : √D ≤ D := sqrt_le_iff.mpr ⟨dn.le,by nlinarith only [dp]⟩
    have g := mul_le_mul_of_nonneg_right
      (qs.trans (mul_le_mul_of_nonneg_left d (by norm_num))) (show 0 ≤ D^2/(n:ℝ) by positivity)
    exact g.trans_eq (by ring)
  rw [mul_add q,mul_add q,add_mul _ (3:ℝ),add_mul (5/2*T)]
  exact add_le_add (add_le_add b₁ b₂) b₃

#print axioms scalar_rate
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
