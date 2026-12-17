import ProductSixthEnvelope
open MeasureTheory Real
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
open Experiments Specification EmpiricalCalibration
variable {E Ω:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace Ω]
variable [MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

/-- The almost-sure pointwise cubic envelope provides both primitive
integrability and the integrated signed row cost, without clipping its tails. -/
theorem integrated_Jsum (μ:Measure Ω)(m:Marks Ω E)(me:MeasMarks m)
    (W:Ω→ℝ)(i₃:Integrable (fun y=>W y^3) μ){C h:ℝ}
    (bound:∀ᵐ z ∂μ,m.Jsum z≤C*h^3*W z^3):
    (∀a,Integrable (m.J a) μ) ∧
    (∫z,m.Jsum z ∂μ) ≤ C*(∫z,W z^3 ∂μ)*h^3 :=by
  have i(a):Integrable (m.J a) μ:=by
    have jmeas:Measurable (m.J a):=by
      unfold Marks.J primitiveCost
      have hu:=me.u a
      have hs:=me.s a
      have hk:=me.k a
      have hr:Measurable (fun z=>m.u a z+m.s a z+m.k a z):=(hu.add hs).add hk
      exact (hk.norm.add ((hs.add hk).norm.mul (hr.norm.add hu.norm))).add (hr.norm.pow_const 3)
    apply (i₃.const_mul (C*h^3)).mono' jmeas.aestronglyMeasurable
    filter_upwards [bound] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (m.Jp a z)]
    exact (show m.J a z≤m.Jsum z by cases a <;> dsimp [Marks.Jsum] <;> linarith only [m.Jp true z,m.Jp false z]).trans hz
  have h0:Integrable m.Jsum μ:=(i true).add (i false)
  have me:=integral_mono_ae h0 (i₃.const_mul (C*h^3)) bound
  rw [integral_const_mul] at me
  exact ⟨i,me.trans_eq (by ring)⟩

theorem native_Jsum_price {p:ℕ}[NeZero p](P:RowLaw p){M C h:ℝ}(mp:0≤M)
    (st:standardRows P)(mom:momentBound P 6 M)(m:Marks (Vec p×Vec p) E)(me:MeasMarks m)
    (bound:∀ᵐ z ∂(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p),m.Jsum z≤C*h^3*productEnvelope z^3):
    let μ:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    (∀a,Integrable (m.J a) μ) ∧
    (∫z,m.Jsum z ∂μ) ≤ C*(∫z,productEnvelope z^3 ∂μ)*h^3 :=by
  obtain ⟨_,_,_,_,cert⟩:=product_sixth_envelope p
  exact integrated_Jsum _ m me productEnvelope ((cert P mp st mom).1 3 (by decide)) bound
end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.native_Jsum_price
