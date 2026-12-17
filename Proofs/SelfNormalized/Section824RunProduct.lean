import SelfNormalized.Section824RunLaws
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

/-- The centered quadratic coordinate used by the multiplier path. -/
def quadPhase (s t w : ℝ) := s*w + t*(w^2-1)

theorem quadPhase_norm (μ : Measure ℝ) (s t : ℝ) :
    ‖phi μ (quadPhase s t)‖ = ‖phi μ (fun w => s*w + t*w^2)‖ := by
  have eq (w : ℝ) : Complex.exp ((quadPhase s t w:ℂ)*Complex.I) =
      Complex.exp (((s*w+t*w^2:ℝ):ℂ)*Complex.I) * Complex.exp (((-t:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    rw [show quadPhase s t w = s*w+t*w^2+ -t by unfold quadPhase; ring]
  unfold phi
  simp_rw [eq]
  rw [integral_mul_const, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem run_damping_product :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ProbabilityMeasure ℝ, ν = runOneLaw ∨ ν = runTwoLaw →
    ∀ {ι : Type} [Fintype ι] (s t : ι → ℝ),
      ‖phi (Measure.pi (fun _ : ι => (ν : Measure ℝ)))
        (fun w => ∑ i, quadPhase (s i) (t i) (w i))‖ ≤
      exp (-c * ∑ i, min 1 ((s i)^2+(t i)^2)) := by
  obtain ⟨c,cp,damp⟩ := both_runs_damping
  refine ⟨c,cp,?_⟩
  intro ν law ι inst s t
  rw [independent_phases _ (fun i => quadPhase (s i) (t i)), norm_prod,
    Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    fun i _ => (quadPhase_norm _ _ _).trans_le (damp ν law _ _)

/-- Directional covariance bound in the actual centered multiplier
coordinates. The stronger raw diagonal coefficient of the second
law is retained in the displayed equality. -/
theorem run_covariance {r : ℝ} (law : runPair ν r) (s t : ℝ) :
    (∫ w, quadPhase s t w ∂(ν : Measure ℝ)) = 0 ∧
    (∫ w, (quadPhase s t w)^2 ∂(ν : Measure ℝ)) =
      s^2 + 2*s*t + (r-1)*t^2 ∧
    (s^2+t^2)/3 ≤ ∫ w, (quadPhase s t w)^2 ∂(ν : Measure ℝ) := by
  let μ := (ν : Measure ℝ)
  have choice : ν = runOneLaw ∨ ν = runTwoLaw := law.elim (fun h => .inl h.1) (fun h => .inr h.1)
  obtain ⟨_,supp,m₁,m₂,m₃⟩ := run_matching choice
  have m₄ := Heat.runPair_moment law
  have mom (j : ℕ) : Integrable (fun w:ℝ => w^j) μ := by
    apply (integrable_const (μ:=μ) ((4:ℝ)^j)).mono' (by fun_prop)
    filter_upwards [supp] with w hw
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hw _
  have idInt : Integrable (fun w : ℝ => w) μ := by simpa using mom 1
  have expr (w : ℝ) : quadPhase s t w = s*w + t*w^2 - t := by unfold quadPhase; ring
  have avg : (∫ w, quadPhase s t w ∂μ) = 0 := by
    simp_rw [expr]
    have ia : Integrable (fun w : ℝ => s*w + t*w^2) μ :=
      (idInt.const_mul s).add ((mom 2).const_mul t)
    rw [integral_sub ia (integrable_const _),
      integral_add (idInt.const_mul s) ((mom 2).const_mul t), integral_const_mul,
      integral_const_mul, integral_const]
    unfold μ
    rw [m₁,m₂]
    simp
  have expr₂ (w : ℝ) : (quadPhase s t w)^2 =
      t^2*w^4 + (2*s*t)*w^3 + (s^2-2*t^2)*w^2 - (2*s*t)*w + t^2 := by
    unfold quadPhase
    ring
  have cov : (∫ w, (quadPhase s t w)^2 ∂μ) = s^2+2*s*t+(r-1)*t^2 := by
    simp_rw [expr₂]
    have i₄ := (mom 4).const_mul (t^2)
    have i₃ := (mom 3).const_mul (2*s*t)
    have i₂ := (mom 2).const_mul (s^2-2*t^2)
    have i₁ := idInt.const_mul (2*s*t)
    have i43 : Integrable (fun w => t^2*w^4 + 2*s*t*w^3) μ := i₄.add i₃
    have i432 : Integrable (fun w => t^2*w^4 + 2*s*t*w^3 + (s^2-2*t^2)*w^2) μ := i43.add i₂
    have i4321 : Integrable (fun w => t^2*w^4 + 2*s*t*w^3 + (s^2-2*t^2)*w^2 - 2*s*t*w) μ :=
      i432.sub i₁
    rw [integral_add i4321 (integrable_const _),
      integral_sub i432 i₁, integral_add i43 i₂, integral_add i₄ i₃,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const]
    unfold μ
    rw [m₁,m₂,m₃,m₄,measureReal_univ_eq_one,one_smul]
    ring
  have rlo : 3 ≤ r := by
    rcases law with ⟨_,h⟩ | ⟨_,h⟩ <;> linarith
  refine ⟨avg,cov, le_trans ?_ cov.ge⟩
  linarith only [sq_nonneg (2*s+3*t),sq_nonneg t,
    mul_nonneg (sub_nonneg.mpr rlo) (sq_nonneg t)]

end SelfNormalized.TwoRunBounds
end
