import SelfNormalized.Section828Symbols
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}

def anchored (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (a:ℝ):RankPlane p→ℂ:=
  translate (center d₀) (jetBand w χ d₀ (a,0))

def gaussValue (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (a:ℝ) (x:Rows n p):ℝ:=
  (∫z,anchored w χ d₀ a z * gaussOsc z x).re

variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ} {d₀ x:Rows n p} {H T:ℝ} {K:NumSpace p→ℝ}

theorem anchored_gauss (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (a:ℝ)
    (x:Rows n p) (z:RankPlane p):
    anchored w χ d₀ a z * gaussOsc z x=
      scatterWeight 4 n (shiftScatter (shift d₀ x) (boxProfile w χ (chartWidth d₀ a))) z *
        gaussCF x z:=by
  have h:planePair z (center d₀)+(∑i,z.2 i*(point x).2 i)=∑i,z.2 i*shift d₀ x i:=by
    simp only [planePair,center,shift,Pi.zero_apply,mul_zero,Pi.neg_apply,Pi.sub_apply,
      mul_sub,Finset.sum_const_zero,Finset.sum_sub_distrib,mul_neg,Finset.sum_neg_distrib]
    ring
  simp only [anchored,jetBand,add_zero]
  rw [translate,gaussOsc,scatterPhase_sum,←mul_assoc, mul_assoc (scatterWeight _ _ _ z),
     ←Complex.exp_add,←add_mul,←Complex.ofReal_add,h,shift_weight]

theorem anchored_shift (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (a:ℝ)
    (x:Rows n p):
    gaussValue w χ d₀ a x=
      (∫z,scatterWeight 4 n (boxProfile w (fun v=>χ (v+shift d₀ x))
        (fun v=>chartWidth d₀ a (v+shift d₀ x))) z * gaussCF x z).re:=by
  unfold gaussValue
  simp_rw [anchored_gauss]
  rfl

theorem anchor_smooth
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (x:Rows n p):
    SmoothBand 4 (scatterOrder p) n H (boxProfile w (fun v=>χ (v+shift d₀ x))
        (fun v=>chartWidth d₀ a (v+shift d₀ x))):=
  shift_smooth hf (shift d₀ x)

#print axioms anchored_shift
end SelfNormalized.TwoRunBounds.Pop
end
