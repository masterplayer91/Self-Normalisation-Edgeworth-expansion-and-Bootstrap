import SelfNormalized.Section829Levels

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

variable {h:Rows n p→ℝ} {C:ℝ}


def gapFactor (p:ℕ) (L C T M:ℝ):ℝ:=C*(3*boxSum p L)+2*T*(1+p*|M|)

omit [NeZero n] [NeZero p] in
theorem gapFactor_pos (p:ℕ) (ln:0≤L) (cp:0<C) (tp:0<T) (M:ℝ):0<gapFactor p L C T M:=by
  have bs:=zero_lt_one.trans_le (boxSum_one p ln)
  unfold gapFactor
  positivity

omit [NeZero p] in
theorem gap_small_cost (tp:0<T):
    C*logWeight n/(n:ℝ)^2*(3*boxSum p L)+2*T/(n:ℝ)^2≤
      gapFactor p L C T M*logWeight n*(1/(n:ℝ)^2):=by
  have e:1≤(1+p*|M|)*logWeight n:=one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (logWeight_one n)
  have v:=mul_le_mul_of_nonneg_left e (by positivity:0≤2*T/(n:ℝ)^2)
  rw [mul_one] at v
  exact (add_le_add le_rfl v).trans_eq (by unfold gapFactor;ring)

omit [NeZero p] in
theorem gap_wide_cost (tp:0<T) (rs:1/(n:ℝ)^2≤r):
    C*logWeight n/(n:ℝ)^2*(3*boxSum p L*r)+(1+p*M)/(n:ℝ)^2*(2*T/(n:ℝ)^2)≤
      gapFactor p L C T M*logWeight n*(1/(n:ℝ)^2)*r:=by
  have m:1+p*M≤(1+p*|M|)*logWeight n:=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self M) (by positivity))).trans
      (le_mul_of_one_le_right (by positivity) (logWeight_one n))
  have lp:0<logWeight n:=zero_lt_one.trans_le (logWeight_one n)
  have v:=mul_le_mul_of_nonneg_right
    (mul_le_mul m rs (by positivity) (by positivity))
    (by positivity:0≤2*T/(n:ℝ)^2)
  rw [show (1+p*M)/(n:ℝ)^2=(1+p*M)*(1/(n:ℝ)^2) by ring]
  exact (add_le_add le_rfl v).trans_eq (by unfold gapFactor;ring)

#print axioms gap_small_cost
#print axioms gap_wide_cost
end SelfNormalized.TwoRunBounds.Pop
end
