import SelfNormalized.Section829Residual
import SelfNormalized.Section829MarkGap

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

def signedFactor (p:ℕ) (L C F:ℝ):ℝ:=C*signedBill p L F+F*(C*boxSum p L)
def totalFactor (p:ℕ) (L C F T M η:ℝ):ℝ:=
  max (max 1 (max (1+p*M) ((1+p*M)*8/η)))
    (max (gapFactor p L C T M) (signedFactor p L C F))
theorem total_one (p:ℕ) (L C F T M η:ℝ):1≤totalFactor p L C F T M η:=
  (le_max_left ..).trans (le_max_left ..)

theorem AtLevel.profiles (l:AtLevel w χ d₀ η L F a H h)
    (hm:momentBound P 6 M) (cp:0<C) (an:AnalysisBound P n 22 C)
    (q:KernelLaw n T w K) (tp:0<T) (hn:0≤H) (rs:1/(n:ℝ)^2≤η/8)
    (dn:∀x,0≤trialDerivative w χ d₀ a x):
    MovingProfiles P w χ d₀ η T M a F (totalFactor p L C F T M η*logWeight n) (moved a h):=by
  let Z:=totalFactor p L C F T M η
  have ep:=l.ep
  have ez:1≤Z:=total_one ..
  have zn:=zero_le_one.trans ez
  have z:Z≤Z*logWeight n:=le_mul_of_one_le_right zn (logWeight_one n)
  have e₁:1+p*M≤Z:=(le_max_left ..).trans ((le_max_right ..).trans (le_max_left ..))
  have e₂:(1+p*M)*8/η≤Z:=(le_max_right ..).trans ((le_max_right ..).trans (le_max_left ..))
  have e₃:gapFactor p L C T M≤Z:=(le_max_left ..).trans (le_max_right ..)
  have e₄:signedFactor p L C F≤Z:=(le_max_right ..).trans (le_max_right ..)
  have rn:0≤1/(n:ℝ)^2:=by positivity
  have ln:0≤logWeight n:=zero_le_one.trans (logWeight_one n)
  have m:Measurable (moved a h):=measurable_const.sub l.cm
  obtain ⟨small,wide⟩:=l.gaps hm cp an q tp rs
  have gap:gapFactor p L C T M*logWeight n*(1/(n:ℝ)^2)≤Z*logWeight n*(1/(n:ℝ)^2):=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e₃ ln) rn
  have signed:C*logWeight n/(n:ℝ)^2*signedBill p L F+F*(C*logWeight n/(n:ℝ)^2*boxSum p L)≤
    Z*logWeight n/(n:ℝ)^2:=by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right e₄ ln) (sq_nonneg (n:ℝ)))
    unfold signedFactor
    apply le_of_eq;ring
  refine ⟨m,l.central,?_,ez.trans z,e₁.trans z,?_,⟨small.1,small.2.trans gap⟩,?_,?_,?_⟩
  · intro x
    rw [moved,sub_sub_cancel,abs_sub_comm]
    exact l.approx _
  · linarith only [(div_le_iff₀ ep).mp (e₂.trans z)]
  · intro r hr re
    obtain ⟨i,u⟩:=wide r hr re
    exact ⟨i,u.trans (mul_le_mul_of_nonneg_right gap (rn.trans hr))⟩
  · have v:=l.signed_estimate an q hn dn (s:=-(1/(n:ℝ)^2)) (by rw [abs_neg,abs_of_nonneg rn])
    dsimp only at v
    rw [recover_inside q] at v
    exact ⟨v.1,(abs_le.mp (v.2.trans signed)).1⟩
  · have v:=l.signed_estimate an q hn dn (s:=1/(n:ℝ)^2) (by rw [abs_of_nonneg rn])
    dsimp only at v
    rw [recover_outside q] at v
    exact ⟨v.1,(abs_le.mp (v.2.trans signed)).2⟩

#print axioms AtLevel.profiles

end SelfNormalized.TwoRunBounds.Pop
end
