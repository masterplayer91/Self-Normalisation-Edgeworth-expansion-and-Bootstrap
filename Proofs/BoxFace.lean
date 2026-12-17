import FittedFace
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoBlockFace
open EmpiricalDensity

/-- Volume of a bounded cross-section of a moving face. Only its Lipschitz
constant in the distinguished numerator coordinate occurs. -/
theorem box_face {Y:Type*} [MeasurableSpace Y] (ν:Measure Y) [SFinite ν]
    (B:Set Y)(Bmeas:MeasurableSet B)(a:Y→ℝ)(b:Y→ℝ→ℝ)(σ l w:ℝ)
    (hl:0≤l)(hs:l<σ)(hw:0≤w)(ha:Measurable a)(hb:Measurable (Function.uncurry b))
    (lip:∀ y x t,|b y x-b y t|≤l*|x-t|):
    (ν.prod volume) {z:Y×ℝ|z.1∈B ∧ |σ*z.2+a z.1-b z.1 z.2|≤w}
       ≤ENNReal.ofReal (4*w/(σ-l))*ν B:=by
  let S:={z:Y×ℝ|z.1∈B ∧ |σ*z.2+a z.1-b z.1 z.2|≤w}
  have hm:MeasurableSet S:=(measurable_fst Bmeas).inter (measurableSet_le
     (continuous_abs.measurable.comp (((measurable_const.mul measurable_snd).add (ha.comp measurable_fst)).sub hb))
     measurable_const)
  let C:=ENNReal.ofReal (4*w/(σ-l))
  have bound(y:Y):volume ((Prod.mk y)⁻¹' S)≤B.indicator (fun _=>C) y:=by
    by_cases hy:y∈B
    · rw [Set.indicator_of_mem hy]
      have sl:=face_slice_volume (b y) σ l (a y) w hl hs hw (lip y)
      have id: (Prod.mk y)⁻¹' S={t:ℝ | |σ*t+a y-b y t|≤w}:=by ext t;simp [S,hy]
      rw [id,←ofReal_measureReal sl.1.ne]
      exact ENNReal.ofReal_le_ofReal sl.2
    · simp [S,hy,Set.preimage]
  change (ν.prod volume) S≤C*ν B
  rw [Measure.prod_apply hm]
  apply (lintegral_mono bound).trans_eq
  rw [lintegral_indicator Bmeas,lintegral_const]
  simp
end SelfNormalized.TwoBlockFace
