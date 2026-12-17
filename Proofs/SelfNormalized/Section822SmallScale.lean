import SelfNormalized.Section822Budget
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}

/-- The cubic power of the scaled frequency gives one additional
factor of n in the denominator, without any extra logarithmic cost. -/
theorem small_scale [NeZero n] [NeZero p] (k:ℕ) (a1:1≤A) (e1:1≤E)
    (ru:rate n p≤1) :
    let z:=((2*A)^3+E)*((k:ℝ)+1)^3*rate n p
    let v:=2*((k:ℝ)*A*√(logSize n p))/√n
    v ≤ z ∧ v^3 ≤ z/n ∧ E*rate n p^2/n ≤ z/n := by
  have an:0≤A:=by linarith
  have en:0≤E:=by linarith
  have rp:=positive_rate n p
  have d1:=logSize_ge_one n p
  have dp:0<logSize n p:=by linarith
  have np:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have b1:1≤(2*A)*((k:ℝ)+1):=one_le_mul_of_one_le_of_one_le (by linarith) (by simp)
  have b3:2*((k:ℝ)*A)≤((2*A)^3+E)*((k:ℝ)+1)^3:=by
    calc
      _ ≤ (2*A)*((k:ℝ)+1) := by nlinarith
      _ ≤ ((2*A)*((k:ℝ)+1))^3 := le_self_pow₀ b1 (by decide)
      _ ≤ _ := by rw [mul_pow]; gcongr; linarith
  have c3:(2*((k:ℝ)*A))^3≤((2*A)^3+E)*((k:ℝ)+1)^3:=by
    calc
      _ ≤ ((2*A)*((k:ℝ)+1))^3 := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      _ ≤ _ := by rw [mul_pow]; gcongr; linarith
  have m3:E≤((2*A)^3+E)*((k:ℝ)+1)^3:=by
    have i:1≤((k:ℝ)+1)^3:=one_le_pow₀ (by simp)
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) i)
  dsimp
  refine ⟨?_,?_,?_⟩
  · calc
      _ = 2*((k:ℝ)*A)*(√(logSize n p)/√n) := by ring
      _ ≤ ((2*A)^3+E)*((k:ℝ)+1)^3*rate n p := by
        rw [rate_sqrt_form]
        exact mul_le_mul b3 (div_le_div_of_nonneg_right
          (le_mul_of_one_le_left (Real.sqrt_nonneg _) d1) (by positivity))
          (by positivity) (by positivity)
  · calc
      _ = (2*((k:ℝ)*A))^3*rate n p/n := by
        rw [rate_sqrt_form]
        have ee: √(logSize n p)^3=logSize n p*√(logSize n p):=by
          rw [pow_succ,Real.sq_sqrt dp.le]
        have ef: √(n:ℝ)^3=(n:ℝ)*√n:=by rw [pow_succ,Real.sq_sqrt np.le]
        rw [div_pow,mul_pow,mul_pow,ee,ef]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right c3 rp.le) np.le
  · exact div_le_div_of_nonneg_right
      (mul_le_mul m3 (by nlinarith) (sq_nonneg _) (by positivity)) np.le
end OrdinaryWildThreeHalves.EvenFit.Signed
