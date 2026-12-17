import KernelPrimitive
import MatchedRowPathJet
open MeasureTheory Function
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open BootstrapInterpolation
variable {Ω E:Type*}[MeasurableSpace Ω][NormedAddCommGroup E][NormedSpace ℝ E]
variable [MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

/-- Each successive integral is taken against a fresh copy of the actual
coupling. The signed integrand in each row removes precisely its degree-zero,
one, and two physical Taylor coefficients. -/
def retainedIntegral (μ:Measure Ω) (m:Marks Ω E) : ℕ→(E→ℝ)→E→ℝ
  | 0, f, x => f x
  | j+1, f, x => ∫ y,retainedIntegral μ m j (m.diffR y f) x ∂μ

theorem actual_retained_integral (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)
    (me:MeasMarks m)(mt:MatchedPrimitives μ m)(iJ:∀b,Integrable (m.J b) μ)
    (j:ℕ){f:E→ℝ}{H:ℝ}(hp:0≤H)(sf:jetBound (3*j) H f)(x:E):
    (rowDiff μ m.r)^[j] f x=retainedIntegral μ m j f x:=by
  induction j generalizing f H x with
  | zero=>rfl
  | succ j ih=>
    have h:jetBound (3*j+3) H f:=by simpa only [Nat.mul_succ] using sf
    have h3:jetBound 3 H f:=⟨h.1.of_le (by exact_mod_cast (show 3≤3*j+3 by omega)),fun w hw=>h.2 w (by omega)⟩
    have h₂:ContDiff ℝ 2 f:=h3.1.of_le (by decide)
    have B(y):jetBound (3*j) (H*m.Jsum y) (m.diffR y f):=diffR_jet m y hp h
    have mh:Measurable (Function.uncurry (fun y=>m.diffR y f)):=(primitive_joint me true h₂).sub (primitive_joint me false h₂)
    have J:Integrable m.Jsum μ:=(iJ true).add (iJ false)
    rw [iterate_succ_apply,actual_step m me mt iJ hp h3,
        param_iter_integral μ μ m.r me.r mh (fun y=>H*m.Jsum y) (J.const_mul _) (fun y=>jet_value (B y))]
    exact integral_congr_ae (ae_of_all μ (fun y=>ih (mul_nonneg hp (m.Jsum_nonneg y)) (B y) x))

/-- Exact finite-sample identity for the iterated native packed law
difference. The independent rows are integrated after removing their matched
lower jets. This applies in particular to the Gaussian-smoothed acceptance
indicator at offsets of one, two, and three rows. -/
theorem kernel_retained_integral (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)
    (me:MeasMarks m)(mt:MatchedPrimitives μ m)(iJ:∀b,Integrable (m.J b) μ)
    (P G:Measure E)[IsProbabilityMeasure P][IsProbabilityMeasure G]
    (pm:Measure.map (m.r true) μ=P)(gm:Measure.map (m.r false) μ=G)
    (j:ℕ)(S:Test E){H:ℝ}(hp:0≤H)(sf:ContDiff ℝ (3*j:ℕ) S.value)
    (B:∀i≤3*j,∀z,‖iteratedFDeriv ℝ i S.value z‖≤H)(x:E):
    ((defect P G)^[j] S).value x=retainedIntegral μ m j S.value x:=by
  rw [primitive_defect_eq μ m me P G pm gm]
  exact actual_retained_integral μ m me mt iJ j hp (jet_of_frechet sf B) x

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The Taylor remainder in the native amplitude coordinate is exactly the
primitive residual, even for the cubic and quartic entries. -/
theorem native_amplitude_remainder {f:E→ℝ}(hf:ContDiff ℝ 2 f)(z u s k l:E):
    let g:=fun t=>f (polynomialRowPath z u s k l t)
    g 1-(g 0+iteratedDeriv 1 g 0+iteratedDeriv 2 g 0/2)=primitiveRem u s (k+l) f z:=by
  intro g
  have h:=native_path_low_jets hf z u s k l
  change g 1-(g 0+iteratedDeriv 1 g 0+iteratedDeriv 2 g 0/2)=_
  rw [show iteratedDeriv 1 g 0=_ from h.2.1, show iteratedDeriv 2 g 0=_ from h.2.2]
  rw [primitiveRem,two_dir _ _ hf]
  simp only [g,polynomialRowPath,one_smul,one_pow,zero_smul,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,add_zero,
    wordD,ddir]
  simp only [map_add,add_assoc]
  ring
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.kernel_retained_integral
#print axioms SelfNormalized.EmpiricalCalibration.native_amplitude_remainder
