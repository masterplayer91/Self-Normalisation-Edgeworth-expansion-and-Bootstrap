import PaperVerified

namespace SelfNormalized.MultipleMarkBound
open Finset
open scoped BigOperators

/-- Aggregate the conditional upper bounds for two or more marks.
The factor Q is the baseline Gaussian tail at the moving threshold. -/
theorem weighted_remainder (n : ℕ) (r H C Q : ℝ) (r0 : 0≤r) (r1 : r≤1)
    (hc : 0≤C) (hq : 0≤Q) (hh : 0≤H) (small : n*r*H≤1/2)
    (g : ℕ → ℝ) (g0 : ∀k,0≤g k) (bound : ∀ k, 2≤k → k≤n → g k≤C*Q*H^k) :
    ∑ j ∈ range (n-1), (n.choose (j+2):ℝ)*r^(j+2)*(1-r)^(n-(j+2))*g (j+2)
      ≤ 2*C*Q*((n:ℝ)*r*H)^2 := by
  let v:ℝ:=n*r*H
  have v0:0≤v:=by dsimp [v];positivity
  have each (j : ℕ) (hj : j∈range (n-1)) :
      (n.choose (j+2):ℝ)*r^(j+2)*(1-r)^(n-(j+2))*g (j+2)
        ≤ C*Q*v^2*(1/2:ℝ)^j := by
    have hn:=mem_range.mp hj
    have gk:=bound (j+2) (by omega) (by omega)
    have ch:(n.choose (j+2):ℝ)≤(n:ℝ)^(j+2):=by exact_mod_cast Nat.choose_le_pow n (j+2)
    have pr:(1-r)^(n-(j+2))≤1:=pow_le_one₀ (by linarith) (by linarith)
    have mulb : (n.choose (j+2):ℝ)*r^(j+2)*(1-r)^(n-(j+2))*g (j+2)
       ≤ (n:ℝ)^(j+2)*r^(j+2)*1*(C*Q*H^(j+2)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right ch (by positivity)) pr
        (pow_nonneg (by linarith) _) (by positivity)) gk (g0 _) (by positivity)
    apply mulb.trans
    calc _ = C*Q*v^2*v^j := by dsimp [v];simp only [mul_pow,pow_add];ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0 small _) (by positivity)
  have h:=sum_le_sum each
  apply h.trans
  rw [←mul_sum]
  calc _ ≤ C*Q*v^2*2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
       _ = _ := by dsimp [v];ring
end SelfNormalized.MultipleMarkBound
#print axioms SelfNormalized.MultipleMarkBound.weighted_remainder
