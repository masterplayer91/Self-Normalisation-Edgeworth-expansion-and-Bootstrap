import SelfNormalized.Section829MarkPowers
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
open SelfNormalized.CubeDensityChart
variable {x y d₀:Rows n p} {D K J A W:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

def cubicAggregate (x:Rows n p) (z:RankPlane p):ℂ:=∑i,jetCubic x z i
def quarticAggregate (x:Rows n p) (z:RankPlane p):ℂ:=∑i,jetQuartic 1 x z i
def jetCoefficient (x:Rows n p) (z:RankPlane p):ℂ:=
  quarticAggregate x z+cubicAggregate x z ^2/2

variable [NeZero n]

theorem cubic_gap (z:RankPlane p) (x y:Rows n p):
    ‖cubicAggregate x z-cubicAggregate y z‖≤2*freqAmp z^3*‖nonlin x-nonlin y‖:=by
  have e (v:Rows n p):cubicAggregate v z=
      (-(momentCross z v:ℂ)-Complex.I*↑(samplePower z.1 v 3)/6)/↑(√(n:ℝ)):=
    sample_cubic z.1 v z.2
  rw [e,e,←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  refine (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le))).trans ?_
  rw [sub_sub_sub_comm,show ∀a b:ℂ,-a- -b= -(a-b) by intros;ring,←sub_div,←mul_sub,←Complex.ofReal_sub,←Complex.ofReal_sub]
  refine (norm_sub_le ..).trans ?_
  simp only [norm_neg,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
    one_mul,Complex.norm_ofNat]
  have c:=(gap_cross z x y).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (freqAmp_ge z) (by decide:2≤3)) (norm_nonneg _))
  have u:=(div_le_self (abs_nonneg _) (by norm_num:(1:ℝ)≤6)).trans
    (gap_power z x y 3 (by decide) (by decide))
  exact (add_le_add c u).trans_eq (by ring)

theorem quartic_gap (z:RankPlane p) (x y:Rows n p):
    ‖quarticAggregate x z-quarticAggregate y z‖≤freqAmp z^4*‖nonlin x-nonlin y‖:=by
  have e (v:Rows n p):quarticAggregate v z= -(samplePower z.1 v 4:ℂ)/12/(n:ℂ):=
    sample_quartic z.1 v z.2
  rw [e,e,←sub_div,←sub_div,show ∀a b:ℂ,-a- -b= -(a-b) by intros;ring,←Complex.ofReal_sub,norm_div,norm_div,
    norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,Complex.norm_natCast]
  refine (div_le_self (by positivity) (by exact_mod_cast (NeZero.one_le:1≤n))).trans ?_
  exact (div_le_self (abs_nonneg _) (by norm_num:(1:ℝ)≤12)).trans (gap_power z x y 4 (by decide) (by decide))

#print axioms cubic_gap
#print axioms quartic_gap
end SelfNormalized.TwoRunBounds.Pop
end
