import SelfNormalized.Section827PopMixProduct
import SelfNormalized.Section827PopMixJet
import SelfNormalized.Section827MixDamp
import SelfNormalized.Section827MixExact
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p]
def mixCost (P:RowLaw p) (a:ℝ):ℝ:=rateCost (mixBudget P)*exp (4*a)

theorem mixCost_pos (hm:momentBound P 6 M) (a:ℝ):0<mixCost P a:=by
  have bn:0<mixBudget P:=zero_lt_one.trans_le (mix_budget_one hm)
  unfold mixCost rateCost;positivity

/-- Pointwise comparison between the population even characteristic function
and the expected fitted r=1 polynomial. All four-row omissions, including the
surviving third-order terms, are charged against the same Gaussian envelope. -/
theorem mix_bound [NeZero n] (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (z:RankPlane p):
    ‖(actual P n z^n + actual P n (flipNum z)^n)/2 - recovered P n z‖ ≤
      mixCost P (mixRate b ρ)/(n:ℝ)^2 * freqAmp z^12 * exp (-mixRate b ρ*min (n:ℝ) (firstEnergy z)):=by
  have en:0≤firstEnergy z:=by unfold firstEnergy;positivity
  have ee:exp (-damping b ρ*min 1 (firstEnergy z/n)) ≤ exp (-mixRate b ρ*min 1 (firstEnergy z/n)):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (mixRate_le bp ru))
      (le_min zero_le_one (div_nonneg en (Nat.cast_nonneg n))))
  have hf:=(actual_damping gap bp ru n z).trans ee
  have hg:=actual_damping gap bp ru n (flipNum z)
  rw [show firstEnergy (flipNum z)=firstEnergy z by simp [firstEnergy,flipNum]] at hg
  have q:=product_bound (freqAmp_ge z) en (mixRate_pos bp ru) (mix_jet std hm n z)
    hf (hg.trans ee) (mixture_damping gap bp ru n z)
  rw [show recovered P n z=mainTerms n (mixture P n z) (mixQuartic P n z) (mixCubic P n z)
    by unfold recovered mainTerms;ring]
  exact q

#print axioms mix_bound
end SelfNormalized.TwoRunBounds.Pop
end
