import SelfNormalized.Section822SmallOrder
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open Section813 Motion
set_option maxHeartbeats 2400000
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {n p k:ℕ} {a L W u r b ρ κ U s:ℝ}

namespace Tiny

theorem budget_small {C:ℝ} (cn:0≤C) (l:ℕ) :
    ∃ δ:ℝ, 0<δ ∧ ∀ (n p k:ℕ) [NeZero n] [NeZero p],
    1≤k → k≤truncOrder (rate n p) → rate n p ≤ δ →
    (C*((k:ℝ)+1)^l*rate n p ≤1 ∧
    C*((k:ℝ)+1)^l*rate n p^2 ≤ 1 ∧
    C*((k:ℝ)+1)^l*exp (((k:ℝ)+1)/16)*rate n p^2 ≤ 1) := by
  obtain ⟨δ,dp,h⟩:=order_small (by positivity:0<C+1) l
  refine ⟨min δ 1,by positivity,?_⟩
  intro n p k _ _ kn ku sr
  obtain ⟨hd,hu⟩:=le_min_iff.mp sr
  have rp:0<rate n p:=positive_rate n p
  have g:=h n p k kn ku hd
  have w:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one:C≤C+1)
        (by positivity:0≤((k:ℝ)+1)^l)) (exp_nonneg (((k:ℝ)+1)/16))) rp.le
  have v:=le_mul_of_one_le_right (by positivity:0≤C*((k:ℝ)+1)^l)
    (one_le_exp_iff.mpr (by positivity:0≤((k:ℝ)+1)/16))
  have t:=w.trans g
  have sqr:rate n p^2≤rate n p:=by rw [sq];exact mul_le_of_le_one_right rp.le hu
  have z:=(mul_le_mul_of_nonneg_right v rp.le).trans t
  exact ⟨z,(mul_le_mul_of_nonneg_left sqr (by positivity)).trans z,
    (mul_le_mul_of_nonneg_left sqr (by positivity)).trans t⟩

end Tiny
end OrdinaryWildThreeHalves.EvenFit.Signed
