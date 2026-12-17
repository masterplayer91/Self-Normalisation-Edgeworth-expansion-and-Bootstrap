import SelfNormalized.Section829BoxJointBase
import SelfNormalized.Section829Box
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 270000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws SelfNormalized.CubeDensityChart
variable {n p:ℕ} {R:Entries p} {κ U D L η ε:ℝ} {x:Rows n p}
open SelfNormalized.Specification (correl)
variable [NeZero p] [NeZero n] {P:RowLaw p}
    {A F s T:ℝ} {w:NumSpace p→ℂ} {K:NumSpace p→ℝ}
    {χ:ScatterSpace p→ℝ} {d₀:Rows n p} {f:Rows n p→ℝ}

theorem shift_borel (wc:Continuous w)
    (lip:∀z,SampleLip (shiftedMode w χ d₀ f s z) ((n:ℝ)^16)):
    Measurable (fun y:Rows n p×NumSpace p=>shiftedMode w χ d₀ f s y.2 y.1):=by
  refine mode_joint _ ?_ lip
  intro x
  let r:NumSpace p:=fun i=>chartWidth d₀ (f x) (shift d₀ x) i+s
  let v:ℂ:=(χ (shift d₀ x):ℂ)
  have hc:Continuous (fun z:NumSpace p=>v*w z):=continuous_const.mul wc
  change Continuous (fun z:NumSpace p=>v*w z*rectFourier z r)
  exact hc.mul (shifted_freq_cont r)

end SelfNormalized.TwoRunBounds.Pop
end
