import MixSmoothMass
import MixSplitInject
import MixR28Ratio
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient CutProjection ShiftedInversion MeasureTheory Real Filter Finset OperatorCylinder
open scoped BigOperators Topology
variable {p k n m s : ℕ} {q M b ρ L σ ε K : ℝ}
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω]

theorem tubes_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → V (p+p))
    (mx : Measurable X) (sp : 0 < σ) (n : ℕ) (w : State p) (I : Fin p → Set ℝ)
    {D C : ℝ} (dp : 0 ≤ D) (fs : Smooth.Strong 0 D (density σ μ (fun _ => 1) X))
    (expi : Integrable (fun z : V (p+p) => Real.exp (-(∑ i,|z i|))))
    (strip_bd : ∀ (j:Fin p) (g:ℝ→ℝ), Measurable g → ∀ ε:ℝ, 0≤ε →
        (∫ z in strip j g ε, Real.exp (-(∑ i,|z i|))) ≤ C*ε)
    (ep : 0 ≤ ε) :
    (μ.prod (freq (p+p))).real (perturbed σ X ⁻¹' tubes n w I ε) ≤ (p:ℝ)*(2*(D*C*ε)) := by
  have cmp (y : V (p+p)) : density σ μ (fun _ => 1) X y ≤ D*Real.exp (-(∑ i,|y i|)) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs,norm_iteratedFDeriv_zero] using fs.2 0 le_rfl y
  have mass (j : Fin p) (g : ℝ → ℝ) (mg : Measurable g) :
      (μ.prod (freq (p+p))).real (perturbed σ X ⁻¹' strip j g ε) ≤ D*C*ε := by
    have fi := smoothed_event_integrable sp μ (fun _ => 1) X measurable_const (integrable_const _) mx
    have m := strip_meas j g mg ε
    rw [perturb_integral μ X mx sp _ m]
    apply (setIntegral_mono_on fi.restrict (expi.const_mul D).restrict m (fun y _ => cmp y)).trans
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (strip_bd j g mg ε ep) dp
  simp only [tubes,Set.preimage_iUnion]
  apply (measureReal_iUnion_fintype_le _).trans
  rw [show (p:ℝ)*(2*(D*C*ε)) = ∑ _ : Fin p, 2*(D*C*ε) by simp]
  refine sum_le_sum fun j _ => ?_
  apply (measureReal_iUnion_fintype_le _).trans
  rw [show 2*(D*C*ε) = ∑ _ : Bool, D*C*ε by simp]
  exact sum_le_sum fun a _ => mass j _ (faceAt_meas _ _ _ _)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.tubes_bound
