import SelfNormalized.Section828JointBounds
import SelfNormalized.Section828JointAbstract
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
variable {g h:RankPlane p→ℂ}

variable [NeZero p] [NeZero n]

/-- Exact joint Fourier identity. The mean on the right keeps the same
observations in the tilted marker and the reflected discrepancy. -/
theorem joint_fubini (hm:momentBound P 6 M)
    (wt:spectralWeight volume a m n U g) (wh:spectralWeight volume c k n V h):
    Integrable (fun x=>(∫z,g z*markJet z x)*(∫u,h u*evenDiff u x)) (sample P n) ∧
    Integrable (fun y:RankPlane p × RankPlane p=>g y.1*h y.2*jointCF P n y.1 y.2) volume ∧
    (∫x,(∫z,g z*markJet z x)*(∫u,h u*evenDiff u x) ∂sample P n)=
      ∫y:RankPlane p × RankPlane p,g y.1*h y.2*jointCF P n y.1 y.2:=by
  let A:=fun x:Rows n p=>((n.choose 1:ℝ)+(n.choose 2:ℝ))*shieldAll x
  let B:=fun z:RankPlane p=>freqAmp z^12
  have ai:Integrable A (sample P n):=(shield_int hm n).const_mul _
  have i:=joint_dominated (A:=A) (B:=B) (J:=markJet) (R:=evenDiff)
    wt.1 wh.1 (markJet_cont n p).measurable (evenDiff_cont n p).measurable
    ai wt.2.1 (weight_int wh) markJet_envelope evenDiff_envelope
  exact joint_abstract (J:=markJet) (R:=evenDiff) (g:=g) (h:=h)
    (Q:=sample P n) (μ:=volume) i

#print axioms joint_fubini
end SelfNormalized.TwoRunBounds.Pop
end
