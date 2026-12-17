import SelfNormalized.Section833Pad
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


open Base
variable {p m : ℕ} [NeZero m] [NeZero n] {A a B L τ : ℝ}
namespace Weights

/-- Deterministic constants K, L, B bound respectively the size of the tilt,
the smoothing and level terms, and the normalized inverse density. -/
theorem cubic_budget (w : Weights ι p) {P : ProbabilityMeasure (Vec p)}
    (s : Moments (P:Measure (Vec p)) M)
    (mn : 0 ≤ M) (kn : 0 ≤ K) (bn : 0 ≤ B) (ln : 0 ≤ L)
    {v : Vec p → ℝ} (vm : Measurable v)
    (v₂ : Integrable (fun x => v x^2) (P : Measure (Vec p)))
    (vb : (∫ x, v x^2 ∂(P : Measure (Vec p))) ≤ 1)
    (cap : ∀ x, |a*v x| ≤ A)
    (bal : n ≤ 3*m) (dn : 1 ≤ D) (atilt : a^2 ≤ K*(D/n)) (dsmall : d^2 ≤ D/n) :
    let T := rowTilt P (fun x => a*v x) (measurable_const.mul vm) cap
    let H := scoreFn (P:Measure (Vec p)) τ d w.forms.quad w.forms.cube w.forms.envelope w.lin
    let W := w.forms.meanWidth w.lin τ d (vectorMean (n:=m))
    let Z := fun x => pad n D M τ B L (W x) (empirical H x ^ 2)
    Integrable Z (sample T m) ∧
    (∫ x, Z x ∂sample T m) ≤ padCost M τ A B K L*(D^3/n) := by
  intro T H W Z
  obtain ⟨pr,li,lz⟩ := w.projection s mn
  obtain ⟨wi,we⟩ := w.block_price (n:=m) s mn vm v₂ vb cap τ d
  obtain ⟨vi,ve⟩ := tilted_mark (n:=m) (w.marginal s) mn pr vm v₂ vb cap τ d
  have en : 0 ≤ energy M τ := by unfold energy; positivity
  exact pad_price mn kn bn ln dn wi vi (we.trans (width_bound mn bal dn atilt dsmall))
      (ve.trans (price_bound en bal dn atilt))

#print axioms cubic_budget
end Weights

end OrdinaryWildThreeHalves.Calibration
