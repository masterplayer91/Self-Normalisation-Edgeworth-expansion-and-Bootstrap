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
variable [NeZero n] [NeZero p]

theorem loss_bound (n p:ℕ) [NeZero n] [NeZero p] (J:Finset (Fin p)) :
    loss J.card (logSize n p) ≤ 5*(rate n p)^2 * (exp (logSize n p)^J.card)⁻¹ := by
  let D:=logSize n p
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have k0:(J.card:ℝ)≤p:=by exact_mod_cast (J.card_le_univ.trans (Fintype.card_fin p).le)
  have de:exp D = exp 1*n*p:=by
    unfold D logSize;rw [exp_add,exp_add,exp_log np,exp_log (zero_lt_one.trans_le pp)]
  have g:(4*J.card+1:ℝ)*exp (-D) ≤ 5*(rate n p)^2:=by
    rw [Real.exp_neg,←div_eq_mul_inv,rate_squared]
    have l:1≤(logSize n p)^3:=one_le_pow₀ (logSize_ge_one n p)
    have q: (4*J.card+1:ℝ)≤5*p:=by linarith
    have e:n*(p:ℝ)≤exp D:=by
      rw [de];exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left np.le
        (one_le_exp (by norm_num))) (by linarith)
    have pp0:0<(p:ℝ):=by linarith
    refine (div_le_div₀ (by positivity) q (by positivity) e).trans ?_
    have a:5*(p:ℝ)/(n*p)=5*(1/(n:ℝ)):=by field_simp;ring
    rw [a]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right l np.le) (by norm_num)
  unfold loss
  rw [show -(((J.card:ℝ)+1)*logSize n p) = -D - J.card*D by unfold D;ring,
    Real.exp_sub,exp_nat_mul,div_eq_mul_inv,←mul_assoc]
  exact mul_le_mul_of_nonneg_right g (by positivity)

end OrdinaryWildThreeHalves.EvenFit.Signed
