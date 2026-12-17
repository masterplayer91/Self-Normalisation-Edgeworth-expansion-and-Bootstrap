import EndpointShield
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Shield Real Filter Set
open scoped Topology ContDiff

theorem denom_upper (t : ℝ) : denom t ≤ max 1 t := by
  have bp : base t ≤ max 1 t := by
    unfold base
    by_cases b : t ≤ 1
    · rw [max_eq_left b]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr b) (smoothTransition.nonneg _))
    · rw [max_eq_right (le_of_not_ge b)]
      nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith)
        (sub_nonneg.mpr (smoothTransition.le_one (4*t-1)))]
  apply sqrt_le_iff.mpr
  have m : 1 ≤ max 1 t := le_max_left ..
  exact ⟨zero_le_one.trans m,bp.trans (by nlinarith)⟩

theorem denom_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ t t' : ℝ, |denom t' - denom t| ≤ C*|t'-t| := by
  obtain ⟨C,cn,b⟩ := relative.1 1
  have bd (t : ℝ) : ‖deriv denom t‖ ≤ C := by
    rw [Real.norm_eq_abs]
    by_cases ht : 0 ≤ t
    · have a := b t ht
      simp only [iteratedDeriv_succ,iteratedDeriv_zero,pow_one] at a
      apply le_of_mul_le_mul_right _ (show 0 < max 1 t from zero_lt_one.trans_le (le_max_left ..))
      exact a.trans (mul_le_mul_of_nonneg_left (denom_upper t) cn)
    have e : denom =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
      filter_upwards [Iio_mem_nhds (show t < 1/4 by linarith)] with y hy
      rw [denom,low (le_of_lt hy),Real.sqrt_one]
    rw [e.deriv_eq,deriv_const,abs_zero]
    exact cn
  have hd := smooth.differentiable (by simp)
  refine ⟨C,cn,fun t t' => ?_⟩
  have e := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=denom) (f':=deriv denom) (fun x _ => (hd x).hasDerivAt.hasDerivWithinAt)
    (fun x _ => bd x) (mem_univ t) (mem_univ t')
  simpa only [Real.norm_eq_abs] using e

theorem ratio_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ε : ℝ, |ε| ≤ 1 →
    |denom (t+ε) / denom t - 1| ≤ C * |ε| := by
  obtain ⟨C,cn,b⟩ := denom_lip
  refine ⟨2*C,by positivity,?_⟩
  intro t ε _
  have tp := pos t
  have e := b t (t+ε)
  rw [add_sub_cancel_left] at e
  rw [div_sub_one tp.ne',abs_div,abs_of_pos tp,div_le_iff₀ tp]
  have z := mul_nonneg (mul_nonneg cn (abs_nonneg ε)) (show 0 ≤ 2*denom t - 1 by linarith [denom_ge t])
  exact e.trans (by nlinarith)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.ratio_bound
