import MixBoundUniform
import ShortTaylorChart
import ShortGaussBasis
/-! Transport formula for an arbitrary measurable event: differentiation of
a signed conditional density under shifts and diagonal rescalings. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology Matrix ContDiff

variable {p : ℕ} {κ K : ℝ}

namespace Density
variable {k : ℕ} {a C : ℝ} {f : Vec p → ℝ}


theorem Q_terms (s : ℕ) (w v u : State p) (df : Differentiable ℝ f) :
    (fun y => Q s w f u y v) = fun y => ∑ j, qTerm s w v f j u y :=
  funext fun y => Q_eval s w v u y df

theorem Fall.diff (h : Fall (k+1) a C f) : Differentiable ℝ f :=
  h.1.differentiable (by simp)

theorem Q_integrable (s : ℕ) (w u : State p) (ap : 0 < a) (cn : 0 ≤ C)
    (h : Fall (k+1) a C f) : Integrable (Q s w f u) := by
  have eq : Q s w f u =
      fun y => ∑ j : Short.index (State p), Q s w f u y (Short.base j) • Short.coord j :=
    funext fun y => Short.splitL _
  rw [eq]
  apply integrable_finset_sum; intro j _
  apply Integrable.smul_const
  rw [Q_terms s w (Short.base j) u h.diff]
  exact integrable_finset_sum _ fun i _ => qTerm_int s w _ ap cn h i u

theorem Q_dom (s : ℕ) (w : State p) (ap : 0 < a) (cn : 0 ≤ C) (h : Fall (k+1) a C f) :
    ∃ M : Vec p → ℝ, Integrable M ∧ ∀ u y, ‖Q s w f u y‖ ≤ M y := by
  choose R ri rb using fun j : Short.index (State p) => qTerm_bound s w (Short.base j) ap cn h
  refine ⟨fun y => ∑ j, (∑ i, R j i y) * ‖Short.coord j‖,?_,?_⟩
  · exact integrable_finset_sum _ (fun j _ =>
      (integrable_finset_sum _ fun i _ => ri j i).mul_const _)
  intro u y
  apply Short.boundL (C:=fun j => ∑ i, R j i y)
  intro j
  rw [Q_eval s w _ u y h.diff]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun i _ => rb j i u y)

open Metric

theorem frame_deriv (s : ℕ) (w u : State p) (B : Set (Vec p))
    (ap : 0 < a) (cn : 0 ≤ C) (h : Fall (k+1) a C f) :
    HasFDerivAt (frame s w B f) (∫ y in B, Q s w f u y) u := by
  obtain ⟨M,mi,mb⟩ := Q_dom s w ap cn h
  let μ := (volume : Measure (Vec p)).restrict B
  let K := fun t y => f (xarg s w y t)
  have km (t : State p) : Measurable (K t) := h.1.continuous.measurable.comp (arg_meas s w t)
  have fi : Integrable (K u) μ := (frame_int s w u ap h).restrict
  have qi : Integrable (Q s w f u) μ := (Q_integrable s w u ap cn h).restrict
  have hD : ∀ᵐ y ∂μ, ∀ t ∈ ball u 1, ‖Q s w f t y‖ ≤ M y :=
    ae_of_all _ fun y t _ => mb t y
  have hd : ∀ᵐ y ∂μ, ∀ t ∈ ball u 1, HasFDerivAt (fun t' => K t' y) (Q s w f t y) t :=
    ae_of_all _ fun y t _ => ((h.diff.comp (arg_diff s w y)) t).hasFDerivAt
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=K) (F':=Q s w f) (x₀:=u) (𝕜:=ℝ) (bound:=M) (μ:=μ) zero_lt_one
    (Eventually.of_forall fun t => (km t).aestronglyMeasurable) fi
    qi.aestronglyMeasurable hD mi.restrict hd

theorem frame_eval (s : ℕ) (w v u : State p) (B : Set (Vec p))
    (ap : 0 < a) (cn : 0 ≤ C) (h : Fall (k+1) a C f) :
    fderiv ℝ (frame s w B f) u v =
      ∑ j, (coeffA w v j u * frame s w B (weighted f j) u
        + coeffB s w v j u * frame s w B (part f j) u) := by
  have qi : Integrable (Q s w f u) ((volume : Measure (Vec p)).restrict B) :=
    (Q_integrable s w u ap cn h).restrict
  rw [(frame_deriv s w u B ap cn h).fderiv, ContinuousLinearMap.integral_apply qi,
    Q_terms s w v u h.diff, integral_finset_sum _ (fun i _ => (qTerm_int s w v ap cn h i u).restrict)]
  exact Finset.sum_congr rfl (fun i _ => qTerm_eval s w v ap cn h i u B)

theorem diff_identity (p s : ℕ) : DiffIdentity p s := by
  intro k a C f ap cn h B w
  have df : Differentiable ℝ (frame s w B f) :=
    fun u => (frame_deriv s w u B ap cn h).differentiableAt
  refine ⟨(jac_diff w).mul df,?_⟩
  intro v u
  unfold dir prob
  rw [((jac_diff w u).hasFDerivAt.mul (df u).hasFDerivAt).fderiv,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul,jac_eval,frame_eval _ _ _ _ _ ap cn h]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Density
end SelfNormalized.FixedEndpoint.Mixed
