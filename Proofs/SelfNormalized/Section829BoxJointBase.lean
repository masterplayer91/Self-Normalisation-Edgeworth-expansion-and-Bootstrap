import SelfNormalized.Section829BoxFrequency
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


omit [NeZero p] in
theorem mode_joint (g:Mode n p) (j:∀x, Continuous (fun z=>g z x))
    (lip:∀z,SampleLip (g z) ((n:ℝ)^16)):
    Measurable (fun y:Rows n p×NumSpace p=>g y.2 y.1):=by
  have i (z:NumSpace p):Measurable (g z):=by
    have one:1≤(n:ℝ):=by exact_mod_cast NeZero.one_le
    obtain ⟨G,e,_,l,_⟩:=(lip z).extend (one_le_pow₀ one)
    have c:LipschitzWith ⟨extensionLoss*(n:ℝ)^16,mul_nonneg ext_pos.le (by positivity)⟩ G:=by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [dist_eq_norm,dist_eq_norm]
      exact l x y
    have eq:g z=G ∘ nonlin:=funext fun x=>(e x).symm
    rw [eq]
    exact c.continuous.measurable.comp (nonlin_measurable n p)
  have k:Measurable (Function.uncurry (g)):=
    measurable_uncurry_of_continuous_of_measurable (u:=g) j i
  exact k.comp measurable_swap

end SelfNormalized.TwoRunBounds.Pop
end
