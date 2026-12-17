import MarkedPlateau
import RawContour
section
open MeasureTheory Real
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CapFourier
/-- Quantitative characteristic bound for a coupled, nonlinear function of the
original iid sample. Its right side contains the exact unnormalized MGF. -/
theorem raw_capped_population_plateau {p n k m : ℕ} (P : RowLaw p)
    (J : Finset (Fin p)) (hJ : J.Nonempty) (hk : J.card ≤ k)
    {q M τ b ρ₀ ρ : ℝ} (hm : momentBound P q M) (hq : 2 ≤ q) (ht : 0 < τ)
    (hb : 0 < b) (hρ₀ : 0 ≤ ρ₀) (hρ : ρ < 1) (hC : projectedGap P k b ρ₀)
    (a c u v : Fin p → ℝ) (D : Fin m → Fin p → ℝ) (θ : Fin m → ℂ)
    {r d K : ℝ} (hr : 0 ≤ r) (freq : r^2 ≤ ∑ j ∈ J, (u j)^2)
    (budget : ρ₀ + 2*exp (2*exponentBound J τ a c)*firstMomentBound J M a c +
      2*(J.card*(M/τ^q)) ≤ ρ)
    (χ χ' χ'' : ℝ → ℝ) (c1 : ∀ y, HasDerivAt χ (χ' y) y)
    (c2 : ∀ y, HasDerivAt χ' (χ'' y) y) (c3 : Continuous χ'')
    (hd : 0 < d) (dh : d ≤ 1/4) (hK : 0 ≤ K)
    (sz : ∀ y, |χ y| ≤ K ∧ |χ' y| ≤ K ∧ |χ'' y| ≤ K)
    (off : ∀ y, y ∉ Set.Icc (-2:ℝ) 2 → χ y = 0 ∧ χ' y = 0 ∧ χ'' y = 0) :
    let μ := (P : Measure (Vec p))
    let rowTilt := cutPhase J τ a c
    let Z := ∫ z, Real.exp (rowTilt z) ∂μ
    let ν := Measure.pi (fun _ : Fin n => μ)
    let V j := @markedSample n p J τ 0 (D j)
    let Q := 10*K*d^2
    let L (j : Fin m) := exp (|(θ j).re| *Q)
    let U (j : Fin m) := ‖θ j‖*Q
    ‖∫ x, (Real.exp (∑ i, rowTilt (x i)):ℂ) * (Complex.exp ((markedSample J τ u v x : ℂ)*Complex.I) *
       ∏ j, Complex.exp (θ j * ((χ (V j x/d)*root0 (V j x) : ℝ):ℂ))) ∂ν‖ ≤
      Z^n * (exp (-(n:ℝ)*((1-ρ^2)/8)*min 1 (r^2/b^2)) *
        ∏ j, (1+4*π*(L j+1+L j*((U j)^2+U j)))) := by
  intro μ rowTilt Z ν V Q L U
  let G := fun x : Fin n → Vec p => Complex.exp ((markedSample J τ u v x:ℂ)*Complex.I) *
    ∏ j, Complex.exp (θ j*((χ (V j x/d)*root0 (V j x):ℝ):ℂ))
  have eb : 0 ≤ exponentBound J τ a c :=
    Finset.sum_nonneg (fun j _ => add_nonneg (mul_nonneg (abs_nonneg _) ht.le)
      (mul_nonneg (abs_nonneg _) (by positivity)))
  have changeMeasure := undo_iid_exponential_tilt μ rowTilt (cutPhase_measurable ..) eb
    (cutPhase_bounded J ht.le a c) n G
  have nz : 0 ≤ Z := integral_nonneg (fun _ => (exp_pos _).le)
  change ‖∫ x, (Real.exp (∑ i, rowTilt (x i)):ℂ)*G x ∂ν‖ ≤ _
  rw [changeMeasure, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nz]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg nz n)
  exact capped_population_plateau P J hJ hk hm hq ht hb hρ₀ hρ hC a c u v D θ hr freq budget
    χ χ' χ'' c1 c2 c3 hd dh hK sz off
end SelfNormalized.CutProjection
end
end
