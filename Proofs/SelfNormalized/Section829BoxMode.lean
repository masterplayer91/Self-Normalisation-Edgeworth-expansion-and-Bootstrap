import SelfNormalized.Section827PopMixChart
import SelfNormalized.Section829Transform
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws SelfNormalized.CubeDensityChart
variable {n p:ℕ} {R:Entries p} {κ U D L η ε:ℝ} {x:Rows n p}

def shiftedMode (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (f:Rows n p→ℝ) (s:ℝ):Mode n p:=
  fun z x=>(χ (shift d₀ x):ℂ)*w z*
    rectFourier z (fun i=>chartWidth d₀ (f x) (shift d₀ x) i+s)

end SelfNormalized.TwoRunBounds.Pop
end
