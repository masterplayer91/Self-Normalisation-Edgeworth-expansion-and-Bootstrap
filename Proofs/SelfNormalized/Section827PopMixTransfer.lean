import SelfNormalized.Section827PopMixChart
import SelfNormalized.Section827PopMixGerm
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p] {d₀ x:Rows n p} {D H H':ℝ} {k k':ℕ}
  {χ:ScatterSpace p→ℝ} {w:NumSpace p→ℂ}

theorem scatter_product (d₀ x:Rows n p) (g:RankPlane p→ℂ) (z:RankPlane p):
    translate (center d₀) g z*(scatterPhase z x*evenPolynomial 1 x z)=
      g z * Complex.exp (↑(∑i,z.2 i*shift d₀ x i)*Complex.I) *evenPolynomial 1 x z:=by
  have h:planePair z (center d₀)+(∑i,z.2 i*(point x).2 i)=∑i,z.2 i*shift d₀ x i:=by
    simp only [planePair,center,shift,Pi.zero_apply,mul_zero,Pi.neg_apply,Pi.sub_apply,
      mul_sub,Finset.sum_const_zero,Finset.sum_sub_distrib,mul_neg,Finset.sum_neg_distrib]
    ring
  rw [translate,scatterPhase_sum,←mul_assoc, mul_assoc (g z),←Complex.exp_add,←add_mul,
    ←Complex.ofReal_add,h]

theorem jet_transfer (dp:0<D) (hd:d₀∉badScatter P n D) (hx:x∉badScatter P n D)
    (unit:∀v,(∀i j,|v (quadraticSlot i j)|<D) → χ v=1)
    (hf:SmoothBand 4 k n H (boxProfile w χ (chartWidth d₀ a)))
    (hg:SmoothBand 4 k' n H' (boxProfile w χ (chartWidth x a)))
    (fi:Integrable (fun z=>translate (center d₀) (jetBand w χ d₀ (a,0)) z*
      (scatterPhase z x*evenPolynomial 1 x z)))
    (gi:Integrable (fun z=>jetBand w χ x (a,0) z*evenPolynomial 1 x z)):
    (∫z,translate (center d₀) (jetBand w χ d₀ (a,0)) z*(scatterPhase z x*evenPolynomial 1 x z))=
      (∫z,jetBand w χ x (a,0) z*evenPolynomial 1 x z):=by
  simp only [jetBand,add_zero,scatter_product,←shift_weight] at fi gi ⊢
  exact same_integral (shift_smooth hf (shift d₀ x)) hg (near_zero dp hd hx unit a) x fi gi

#print axioms jet_transfer
end SelfNormalized.TwoRunBounds.Pop
end
