import HD44.WZScalarDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {a b c d e f p q r s U V P T Q Z W : ℂ} {X : ℝ → ℂ}

namespace Scalar
variable {h F G : ℝ → ℂ}
local notation "L" => 𝓝[≠] (0:ℝ)


theorem E.limit (e : E h F c a b) (hz : Tendsto h L (𝓝 0)) (ne : ∀ᶠ t in L,h t ≠ 0) :
    Tendsto F L (𝓝 c) := by
  unfold E at e
  have w := ((tendsto_const_nhds (x:=c)).add (hz.mul_const a)).add
    ((hz.pow 2).mul (e.add_const b))
  simp only [zero_mul,zero_pow (by decide : 2≠0),add_zero] at w
  refine w.congr' ?_
  filter_upwards [ne] with t ht
  unfold err
  try dsimp only
  field_simp
  ring

theorem E.ratio (e : E h F 0 a b) (hz : Tendsto h L (𝓝 0)) (ne : ∀ᶠ t in L,h t ≠ 0) :
    Tendsto (fun t => F t / h t) L (𝓝 a) := by
  unfold E at e
  have w := (hz.mul (e.add_const b)).const_add a
  simp only [zero_mul,add_zero] at w
  refine w.congr' ?_
  filter_upwards [ne] with t ht
  unfold err
  try dsimp only
  field_simp
  ring

theorem E.mul (ef : E h F c a b) (eg : E h G d p q)
    (hz : Tendsto h L (𝓝 0)) (ne : ∀ᶠ t in L,h t ≠ 0) :
    E h (fun t => F t*G t) (c*d) (a*d+c*p) (b*d+a*p+c*q) := by
  have lim := eg.limit hz ne
  have pol := ((tendsto_const_nhds (x:=c)).add (hz.mul_const a)).add ((hz.pow 2).mul_const b)
  unfold E at *
  have w := (((ef.mul lim).add (pol.mul eg)).add (hz.mul_const (a*q+b*p))).add
    ((hz.pow 2).mul_const (b*q))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero] at w
  refine w.congr' ?_
  filter_upwards [ne] with t ht
  unfold err
  try dsimp only
  field_simp
  ring

theorem E.exp (ef : E h F 0 a b) (hz : Tendsto h L (𝓝 0)) (ne : ∀ᶠ t in L,h t ≠ 0) :
    E h (fun t => Complex.exp (F t)) 1 a (b+a^2/2) := by
  have l := ef.limit hz ne
  have r := ef.ratio hz ne
  let R (z : ℂ) := Complex.exp z - (1+z+z^2/2)
  have u : Tendsto (fun t => R (F t)/(h t)^2) L (𝓝 0) := by
    have w := ((r.norm.pow 2).mul l.norm).mul l.norm.rexp
    simp only [norm_zero,mul_zero,zero_mul] at w
    refine squeeze_zero_norm (fun t => ?_) w
    rw [norm_div,norm_pow,norm_div,div_pow]
    have g := Complex.norm_exp_sub_sum_le_norm_mul_exp (F t) 3
    norm_num [sum_range_succ,Nat.factorial] at g
    refine (div_le_div_of_nonneg_right g (sq_nonneg _)).trans_eq ?_
    ring
  unfold E at *
  have w := (u.add ef).add (((r.pow 2).sub_const (a^2)).div_const 2)
  simp only [sub_self,zero_div,add_zero] at w
  refine w.congr' ?_
  filter_upwards [ne] with t ht
  unfold err R
  linear_combination (a^2/2) * (mul_inv_cancel₀ (pow_ne_zero 2 ht))

end Scalar
end HD44.Six.Counts.SparseRank.Tiles
