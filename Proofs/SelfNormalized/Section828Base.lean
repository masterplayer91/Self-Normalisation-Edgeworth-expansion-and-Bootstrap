import SelfNormalized.Section827MixDamp
import SelfNormalized.Section827TubeWeight
import SelfNormalized.Section827MixExact
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}


def doubleArm (n:ℕ) (z u:RankPlane p) (y:Fin p→ℝ) : ℂ :=
  mixArm (lin n z y) (quad n z y) * rowWave n u y

def doubleRef (n:ℕ) (z u:RankPlane p) (y:Fin p→ℝ) : ℂ :=
  mixArm (lin n z y) (quad n z y) * mixArm (lin n u y) (quad n u y)

def doubleMark (n:ℕ) (z:RankPlane p) (k:ℕ) (y:Fin p→ℝ) : ℂ :=
  if k=0 then 1 else if k=1 then evenSymbol 1 (lin n z y) (quad n z y)
  else oddSymbol (lin n z y) (quad n z y)

def doubleRate (b ρ:ℝ):ℝ:=mixRate b ρ / 2

end SelfNormalized.TwoRunBounds.Pop
end
