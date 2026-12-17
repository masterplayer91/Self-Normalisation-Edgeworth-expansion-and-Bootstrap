import SelfNormalized.Section828Base
import SelfNormalized.Section827JoinTheorem
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}


def markJet (z:RankPlane p) (x:Rows n p) : ℂ :=
  scatterPhase z x * (polynomialLayer 1 x z 1 + polynomialLayer 1 x z 2)

def rawOsc (u:RankPlane p) (x:Rows n p) : ℂ :=
  Complex.exp ((planePair u (point x):ℂ)*Complex.I)

def gaussOsc (u:RankPlane p) (x:Rows n p) : ℂ :=
  scatterPhase u x * gaussCF x u

def evenDiff (u:RankPlane p) (x:Rows n p) : ℂ :=
  (rawOsc u x + rawOsc (flipNum u) x)/2 - gaussOsc u x

def jointCF (P:RowLaw p) (n:ℕ) (z u:RankPlane p) : ℂ :=
  ∫x,markJet z x * evenDiff u x ∂sample P n

end SelfNormalized.TwoRunBounds.Pop
end
