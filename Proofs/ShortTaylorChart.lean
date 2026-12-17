import MixBoundFrame
/-! Derivatives in the fixed-event coordinates. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology Matrix ContDiff
namespace Density
variable {p : ℕ} {f : Vec p → ℝ}

private def leftCoord (j : Fin p) : State p →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Vec p) (Vec p))
private def rightCoord (j : Fin p) : State p →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (Vec p) (Vec p))

private theorem scale_d (w u : State p) (j : Fin p) :
    HasFDerivAt (fun u => scale w u j)
      (deriv Shield.denom (u.2 j + w.2 j) • rightCoord j) u := by
  exact ((Shield.smooth.differentiable (by simp) (u.2 j+w.2 j)).hasDerivAt.comp_hasFDerivAt u
    ((rightCoord j).hasFDerivAt.add_const (w.2 j)))

private theorem offset_d (s : ℕ) (w u : State p) (j : Fin p) :
    HasFDerivAt (fun u => offset s w u j)
      (deriv (clamp s) (u.1 j) • leftCoord j) u := by
  exact (((clamp_smooth s).differentiable (by simp) (u.1 j)).hasDerivAt.comp_hasFDerivAt u
    (leftCoord j).hasFDerivAt).add_const (w.1 j)

private theorem scale_eval (w v u : State p) (j : Fin p) :
    fderiv ℝ (fun u => scale w u j) u v = scale w u j * coeffA w v j u := by
  rw [(scale_d w u j).fderiv]
  change deriv Shield.denom (u.2 j+w.2 j) * v.2 j =
    Shield.denom (u.2 j+w.2 j) * (_ / Shield.denom (u.2 j+w.2 j) * v.2 j)
  rw [← mul_assoc, mul_div_cancel₀ _ (Shield.pos _).ne']

theorem jac_diff (w : State p) : Differentiable ℝ (jac w) := by
  intro u
  exact (HasFDerivAt.finset_prod (u := Finset.univ)
    (g := fun j t => scale w t j) (fun j _ => scale_d w u j)).differentiableAt

theorem jac_eval (w v u : State p) :
    fderiv ℝ (jac w) u v = jac w u * ∑ j, coeffA w v j u := by
  unfold jac
  rw [fderiv_finset_prod (g := fun j t => scale w t j)
        (fun j _ => (scale_d w u j).differentiableAt), ContinuousLinearMap.sum_apply,
        Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, scale_eval, ← mul_assoc,
    Finset.prod_erase_mul _ _ hj]

private theorem arg_coord_diff (s : ℕ) (w u : State p) (y : Vec p) (j : Fin p) :
    DifferentiableAt ℝ (fun t => xarg s w y t j) u :=
  (((scale_d w u j).mul_const (y j)).sub (offset_d s w u j)).differentiableAt

theorem arg_diff (s : ℕ) (w : State p) (y : Vec p) : Differentiable ℝ (xarg s w y) := by
  intro u
  exact differentiableAt_pi.mpr (arg_coord_diff s w u y)

theorem arg_eval (s : ℕ) (w v u : State p) (y : Vec p) (j : Fin p) :
    fderiv ℝ (xarg s w y) u v j = coeffA w v j u * xarg s w y u j + coeffB s w v j u := by
  have hd := fderiv_pi (φ := fun j t => xarg s w y t j) (arg_coord_diff s w u y)
  change fderiv ℝ (fun t j => xarg s w y t j) u v j = _
  rw [hd, ContinuousLinearMap.pi_apply]
  change fderiv ℝ (fun t => scale w t j * y j - offset s w t j) u v = _
  rw [fderiv_sub ((scale_d w u j).mul_const (y j)).differentiableAt
    (offset_d s w u j).differentiableAt, ContinuousLinearMap.sub_apply,
    fderiv_mul_const (scale_d w u j).differentiableAt, ContinuousLinearMap.smul_apply,
    smul_eq_mul, scale_eval, (offset_d s w u j).fderiv]
  change y j * (scale w u j * coeffA w v j u) - deriv (clamp s) (u.1 j) * v.1 j = _
  unfold xarg affineIn coeffB
  ring

private theorem expand_coord (x : Vec p) : x = ∑ i, x i • basis i := by
  ext j
  simp [basis, Finset.sum_apply, mul_ite]

theorem Q_eval (s : ℕ) (w v u : State p) (y : Vec p) (df : Differentiable ℝ f) :
    Q s w f u y v = ∑ j, (coeffA w v j u * weighted f j (xarg s w y u) +
      coeffB s w v j u * part f j (xarg s w y u)) := by
  change fderiv ℝ (f ∘ xarg s w y) u v = _
  rw [fderiv_comp u (df _) (arg_diff s w y u), ContinuousLinearMap.comp_apply,
    expand_coord (fderiv ℝ (xarg s w y) u v), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, arg_eval]
  unfold weighted part
  ring

end Density
end SelfNormalized.FixedEndpoint.Mixed
