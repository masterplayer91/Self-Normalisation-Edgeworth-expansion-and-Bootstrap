import SelfNormalized.Section824RunPlane
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

def flipNum (z:RankPlane p):RankPlane p:=(-z.1,z.2)

@[simp] theorem flipNum_flipNum (z:RankPlane p): flipNum (flipNum z)=z:=by simp [flipNum]


end SelfNormalized.TwoRunBounds
end
