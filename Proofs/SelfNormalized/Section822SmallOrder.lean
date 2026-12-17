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

/-- Polynomial costs in the Bonferroni order can be combined with a small
exponential price without reducing the available order of truncation. -/
theorem order_small {C:ℝ} (cp:0<C) (l:ℕ) :
    ∃ δ:ℝ, 0<δ ∧ ∀ (n p k:ℕ) [NeZero n] [NeZero p],
    1≤k → k≤truncOrder (rate n p) → rate n p ≤ δ →
    C*((k:ℝ)+1)^l*exp (((k:ℝ)+1)/16)*rate n p ≤1 := by
  let F:=16*((l:ℝ)+1)
  have fp:0<F:=by unfold F; positivity
  let G:=C*F^l
  have gp:0<G:=by unfold G; positivity
  refine ⟨min 1 (exp (-2*(1+log G))),by positivity,?_⟩
  intro n p k _ _ _ ku sr
  have rp:=positive_rate n p
  have ru:rate n p≤1:=sr.trans (min_le_left _ _)
  have lk:=Real.log_le_log rp (sr.trans (min_le_right _ _))
  rw [Real.log_exp] at lk
  let x:ℝ:=k+1
  have xp:0<x:=by unfold x; positivity
  have xu:x ≤ 6-4*log (rate n p):=by
    have kc:(k:ℝ)≤(truncOrder (rate n p):ℝ):=by exact_mod_cast ku
    unfold truncOrder at kc
    rw [Real.log_div (exp_pos _).ne' rp.ne',Real.log_exp] at kc
    have ce:=Nat.ceil_lt_add_one (show 0≤4*(1-log (rate n p)) by
      linarith [Real.log_nonpos rp.le ru])
    unfold x; linarith
  have xf:x ≤ F*exp (x/F):=by
    rw [mul_comm,←div_le_iff₀ fp]; linarith [Real.add_one_le_exp (x/F)]
  have pf:=pow_le_pow_left₀ xp.le xf l
  rw [mul_pow,←Real.exp_nat_mul] at pf
  have es:(l:ℝ)*(x/F)≤x/16:=by
    rw [←mul_div_assoc,div_le_div_iff₀ fp (by norm_num)]
    unfold F; nlinarith
  calc
    _ ≤ C*(F^l*exp (x/16))*exp (x/16)*rate n p := by
      have p1:=pf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr es)
        (pow_nonneg fp.le l))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left p1 cp.le) (exp_pos _).le) rp.le
    _ = G*exp (x/8)*rate n p := by
      rw [show x/8=x/16+x/16 by ring,Real.exp_add]; unfold G; ring
    _ ≤ 1 := by
      rw [←Real.exp_log gp,←Real.exp_log rp,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
      linear_combination xu / 8 + lk / 2
end OrdinaryWildThreeHalves.EvenFit.Signed
