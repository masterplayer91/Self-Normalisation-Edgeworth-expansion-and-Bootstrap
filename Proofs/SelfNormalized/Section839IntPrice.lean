import SelfNormalized.Section839IntWidth
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base EvenFit.Motion EvenFit.Moving
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {σ K G R D d χ:ℝ}

/-- Geometric remainder from the outer frequency band. -/
theorem interval_pow (mp:0<(m:ℝ)) (sn:0≤σ) (su:σ<1) :
    σ^m ≤ 1/((m:ℝ)*(1-σ)) := by
  have t : 0 < 1-σ := sub_pos.mpr su
  have h1 : σ ≤ exp (-(1-σ)) := by linarith [add_one_le_exp (-(1-σ))]
  refine (pow_le_pow_left₀ sn h1 m).trans ?_
  rw [← exp_nat_mul, mul_neg, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (mul_pos mp t)
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

def intervalPrice (K G σ:ℝ) := max K (48/43*(2*G + (2*K*G+6/(1-σ))))

/-- All bounds are uniform over the block length. The reference mesh is
K D²/n, but the final profile denominator uses exactly D²/n. -/
theorem interval_price (np:0<(n:ℝ)) (bal:n≤3*m) (kg:3≤K) (do':1≤D)
    (sn:0≤σ) (su:σ<1) (gp:0≤G) (dn:0≤d) (rp:0<R)
    (freq:1/((K*D^2/n)*√n)≤R) :
    48/43*(√((n:ℝ)/m)*G)*d +
       48/43*(1/(R*√m)*G+2*σ^m) ≤ intervalPrice K G σ * (d+D^2/n) := by
  have nb : (n:ℝ)≤3*(m:ℝ) := by exact_mod_cast bal
  have mp : 0<(m:ℝ) := by linarith
  have dp := zero_lt_one.trans_le do'
  have kp : 0<K := by linarith
  have t := sub_pos.mpr su
  have rat : √((n:ℝ)/m) ≤ 2 := by
    apply (sqrt_le_iff).mpr
    exact ⟨by norm_num,(div_le_iff₀ mp).mpr (by linarith)⟩
  have ratio : √n/√m ≤ 2 := by rw [← Real.sqrt_div np.le]; exact rat
  have band : 1/(R*√m) ≤ 2*K*(D^2/n) := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < 1/((K*D^2/n)*√n)) freq
    rw [one_div_one_div] at h
    calc 1/(R*√m) = (1/R)/√m := by rw [div_div]
         _ ≤ ((K*D^2/n)*√n)/√m := div_le_div_of_nonneg_right h (by positivity)
         _ = (√n/√m)*(K*(D^2/n)) := by ring
         _ ≤ 2*(K*(D^2/n)) := mul_le_mul_of_nonneg_right ratio (by positivity)
         _ = _ := by ring
  have geom : σ^m ≤ 3/(1-σ)*(D^2/n) := by
    apply (interval_pow mp sn su).trans
    have di : 1 ≤ D^2 := by nlinarith
    have r1 : 1/(m:ℝ) ≤ 3*(D^2/n) := by
      rw [←mul_div_assoc,div_le_div_iff₀ mp np,one_mul]
      exact nb.trans (mul_le_mul_of_nonneg_right (by linarith) mp.le)
    calc 1/((m:ℝ)*(1-σ)) = (1/m)/(1-σ) := by rw [div_div]
         _ ≤ (3*(D^2/n))/(1-σ) := div_le_div_of_nonneg_right r1 t.le
         _ = _ := by ring
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rat gp) dn
  have h₂ := mul_le_mul_of_nonneg_right band gp
  have h₃ := mul_nonneg (show 0≤2*K*G+6/(1-σ) by positivity) dn
  have h₄ := mul_nonneg gp (show 0 ≤ D^2/n by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right K _) (by positivity : 0≤d+D^2/n))
  rw [show 6/(1-σ)=2*(3/(1-σ)) by ring] at h₃ ⊢
  linarith only [h₁,h₂,h₃,h₄,geom]
#print axioms interval_price
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
