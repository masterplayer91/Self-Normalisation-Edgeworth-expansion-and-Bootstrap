import AdaptiveSources
import IidTilt
open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open CutProjection ScalarMarked
/-- Exact normalized moment of an arbitrary selected tilted block, expressed using
the two raw row mgfs defined on the original experiment. -/
theorem normalized_mark {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (f g:Ω→ℝ) (fm:Measurable f) (a:ℝ) {K:ℝ} (Kn:0≤K) (fb:∀u,|a*f u|≤K)
    (k l:ℕ) (d c:ℝ):
    let θ:=fun u=>a*f u
    let Z:=∫u,exp (θ u) ∂μ
    let M:=∫u,exp (θ u+d*g u) ∂μ
    let H:=Z^(k+l)/exp (((k+l:ℕ):ℝ)*c)
    let ν:=μ.withDensity (fun u=>ENNReal.ofReal (likelihood μ θ u))
    H*(∫u,exp (d*rowsum g u) ∂(array ν k))=blockFactor k l M Z c:=by
  intro θ Z M H ν
  have tm:Measurable θ:=measurable_const.mul fm
  have zi:Integrable (fun x=>exp (θ x)) μ:=(integrable_const (μ:=μ) (exp K)).mono' tm.exp.aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (abs_le.mp (fb x)).2)
  have zp:0<Z:=integral_exp_pos zi
  have mg:=IidTilt.block_mgf μ θ tm Kn fb k (fun u=>d*g u)
  change (∫u,exp (∑i,d*g (u i)) ∂(array ν k))=(M/Z)^k at mg
  simp_rw [←Finset.mul_sum] at mg
  change H*(∫u,exp (d*∑i,g (u i)) ∂(array ν k))=_
  rw [mg];unfold H blockFactor;rw [div_pow,pow_add];field_simp;ring

/-- The zero offset normalizes the two-block mass. -/
theorem normalized_mass (k l:ℕ) (z c:ℝ):
  blockFactor k l z z c=z^(k+l)/exp (((k+l:ℕ):ℝ)*c):=by rw [pow_add];rfl
end SelfNormalized.AdaptiveMarks
end
