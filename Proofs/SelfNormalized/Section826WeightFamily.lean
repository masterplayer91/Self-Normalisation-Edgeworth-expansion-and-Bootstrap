import SelfNormalized.Section826WeightBand
import SelfNormalized.Section826WeightDerivative
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open scoped ContDiff

/-- A family of scatter profiles indexed by the numerator frequency s.
Only the zeroth and highest derivative need uniform L¹ bounds. -/
def SmoothBand (m k n : ℕ) (H : ℝ) (f : RankPlane p → ℂ) : Prop :=
  Measurable f ∧ ∀ s : degreeSlots p 1 → ℝ, ‖s‖ ≤ (n:ℝ)^m →
    let u := fun x => f (s,x)
    ContDiff ℝ (scatterOrder p : ℕ∞) u ∧
    (∀ j : ℕ, j ≤ scatterOrder p → Integrable (iteratedFDeriv ℝ j u) volume) ∧
    (∫ x, ‖u x‖) ≤ H * (1+‖s‖)^k ∧
    (∫ x, ‖iteratedFDeriv ℝ (scatterOrder p) u x‖) ≤ H * (1+‖s‖)^k

def scatterFactor (p : ℕ) : ℝ :=
  ((2 * π)^Fintype.card (degreeSlots p 2))⁻¹

/-- The normalized partial Fourier transform of a profile restricted to
the numerator band. No scatter frequencies are discarded. -/
def scatterWeight (m n : ℕ) (f : RankPlane p → ℂ) (z : RankPlane p) : ℂ :=
  if ‖z.1‖ ≤ (n:ℝ)^m then
    (scatterFactor p : ℂ) * scatterTransform (fun x => f (z.1,x)) z.2
  else 0

theorem measurable_scatterWeight {f : RankPlane p → ℂ} (hf : Measurable f) (m n : ℕ) :
    Measurable (scatterWeight m n f) := by
  let F := fun u : RankPlane p × (degreeSlots p 2 → ℝ) =>
    Complex.exp ((-(∑ i, u.2 i * u.1.2 i) : ℝ) * Complex.I) * f (u.1.1,u.2)
  have h : Measurable F := by
    unfold F
    refine Measurable.mul ?_ (hf.comp (by fun_prop))
    fun_prop
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (measurable_const.mul h.stronglyMeasurable.integral_prod_right'.measurable)
    measurable_const

theorem smoothBand_decay {f : RankPlane p → ℂ} (hf : SmoothBand m k n H f) :
    BandDecay m k n (scatterFactor p * 2^scatterOrder p * H) (scatterWeight m n f) := by
  refine ⟨measurable_scatterWeight hf.1 _ _, ?_, ?_⟩
  · intro z hz
    rw [scatterWeight, if_neg (not_le.mpr hz)]
  intro z hz
  obtain ⟨hc, hi, lo, top⟩ := hf.2 z.1 hz
  have nn : 0 ≤ scatterFactor p := by unfold scatterFactor; positivity
  rw [scatterWeight, if_pos hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nn,
    mul_assoc, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (scatterTransform_decay hc hi lo top z.2) nn

/-- Uniform spectral estimates obtained from spatial derivative bounds.
The constant is determined before the design and the profiles are chosen. -/
theorem spectral_of_smoothBand (p : ℕ) (ap : 0 < a) (hn : 0 ≤ H) (m k : ℕ) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, ∀ [NeZero n], ∀ f : RankPlane p → ℂ,
      SmoothBand m k n H f →
      spectralWeight volume a (m * firstOrder p k) n U (scatterWeight m n f) := by
  have h : 0 ≤ scatterFactor p * 2^scatterOrder p * H := by unfold scatterFactor; positivity
  obtain ⟨U, u, wt⟩ := spectral_of_band p ap h m k
  exact ⟨U, u, fun n _ f hf => wt n _ (smoothBand_decay hf)⟩

/-- With compact scatter support the intermediate integrability
conditions are automatic. -/
theorem smoothBand_of_compact {f : RankPlane p → ℂ} (hf : Measurable f)
    (h : ∀ s : degreeSlots p 1 → ℝ, ‖s‖ ≤ (n:ℝ)^m →
      let u := fun x => f (s,x)
      ContDiff ℝ (scatterOrder p : ℕ∞) u ∧ HasCompactSupport u ∧
      (∫ x, ‖u x‖) ≤ H * (1+‖s‖)^k ∧
      (∫ x, ‖iteratedFDeriv ℝ (scatterOrder p) u x‖) ≤ H * (1+‖s‖)^k) :
    SmoothBand m k n H f := by
  refine ⟨hf, ?_⟩
  intro s hs
  obtain ⟨hc,comp,lo,top⟩ := h s hs
  refine ⟨hc, ?_, lo, top⟩
  intro j hj
  exact (hc.continuous_iteratedFDeriv (m:=j) (by exact_mod_cast hj)).integrable_of_hasCompactSupport
    (comp.iteratedFDeriv j)

#print axioms spectral_of_smoothBand
#print axioms smoothBand_of_compact

end SelfNormalized.TwoRunBounds
end
