import SelfNormalized.Section829MarkTaylor
import SelfNormalized.Section829MarkCosts
import SelfNormalized.Section829MarkOsc
import SelfNormalized.Section829MarkAlgebra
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


def liftMark (z:RankPlane p) (x:Rows n p):ℂ:=scatterPhase z x*jetFull x z

def coeffCost (p:ℕ):ℝ:=1+2*leadCost ((p:ℝ)*2)*√(1+(p:ℝ)*8)

theorem coeffCost_pos (p:ℕ):0<coeffCost p:=uniformCost_pos p

variable [NeZero p] [NeZero n]

theorem MarkSafe.coeff (h:MarkSafe κ x) (z:RankPlane p):
    ‖jetCoefficient x z‖≤2*leadCost ((p:ℝ)*2)*√(sixthWidth x)*freqAmp z^6 ∧
    ‖jetCoefficient x z‖≤coeffCost p * freqAmp z^6 ∧
    ‖cubicAggregate x z‖≤coeffCost p * freqAmp z^6:=by
  have kn:0≤(p:ℝ)*2:=by positivity
  obtain ⟨q,c⟩:=jet_leading_six (r:=1) (by norm_num) kn h.size z
  have l:‖quarticAggregate x z‖≤leadCost ((p:ℝ)*2)*√(sixthWidth x)*freqAmp z^6:=
    (norm_sum_le ..).trans q
  have r:‖cubicAggregate x z‖^2≤leadCost ((p:ℝ)*2)*√(sixthWidth x)*freqAmp z^6:=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans c
  have s:‖jetCoefficient x z‖≤2*leadCost ((p:ℝ)*2)*√(sixthWidth x)*freqAmp z^6:=by
    unfold jetCoefficient
    refine (norm_add_le ..).trans ?_
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    linarith only [r,l,sq_nonneg ‖cubicAggregate x z‖]
  have v:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h.width)
    (leadCost_pos kn).le) (by positivity:0≤freqAmp z^6)
  have ge:=one_le_pow₀ (n:=6) (freqAmp_ge z)
  refine ⟨s,?_ ,?_⟩
  · unfold coeffCost
    linarith only [s,v,ge]
  unfold coeffCost
  linarith only [v,r,ge,sq_nonneg ‖cubicAggregate x z‖,sq_nonneg (‖cubicAggregate x z‖-1)]

omit [NeZero p] [NeZero n] in
theorem liftMark_form (z:RankPlane p) (x:Rows n p):
    liftMark z x=gaussOsc z x*jetCoefficient x z:=by
  rw [liftMark,jet_full_identity,gaussOsc,jetCoefficient,cubicAggregate,quarticAggregate]
  ring

theorem MarkSafe.lift_size (h:MarkSafe κ x) (z:RankPlane p):
    ‖liftMark z x‖≤(2*leadCost ((p:ℝ)*2)*√(sixthWidth x))*freqAmp z^12*markDecay κ n z:=by
  rw [liftMark_form,norm_mul,gaussOsc,norm_mul,scatterPhase_sum,
    Complex.norm_exp_ofReal_mul_I,one_mul,mul_comm]
  have kn:=leadCost_pos (by positivity:0≤(p:ℝ)*2)
  exact mul_le_mul ((h.coeff z).1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (freqAmp_ge z) (by decide:6≤12)) (by positivity)))
    (h.damp z) (norm_nonneg _) (by positivity)

theorem MarkSafe.lift_lip (hx:MarkSafe κ x) (hy:MarkSafe κ y) (z:RankPlane p):
    ‖liftMark z x-liftMark z y‖≤(1+5*coeffCost p)*‖nonlin x-nonlin y‖*
      freqAmp z^12*markDecay κ n z:=by
  have vn:=norm_nonneg (nonlin x-nonlin y)
  have bn:=(coeffCost_pos p).le
  have wn:0≤markDecay κ n z:=(exp_pos _).le
  rw [liftMark_form,liftMark_form]
  have g:=osc_diff_bound (freqAmp_ge z) vn wn (scatter_phase_gap z x y)
    (gauss_gap z (hx.damp z) (hy.damp z)) (hx.damp z)
    (by rw [scatterPhase_sum,Complex.norm_exp_ofReal_mul_I])
  have f:=square_pair_bound (freqAmp_ge z) vn bn (quartic_gap z x y)
    (cubic_gap z x y) (hx.coeff z).2.2 (hy.coeff z).2.2
  have e:‖gaussOsc z y‖≤markDecay κ n z:=by
    rw [gaussOsc,norm_mul,scatterPhase_sum,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact hy.damp z
  exact coefficient_product_bound (freqAmp_ge z) vn wn bn g f (hx.coeff z).2.1 e

#print axioms MarkSafe.lift_lip
#print axioms MarkSafe.lift_size
end SelfNormalized.TwoRunBounds.Pop
end
