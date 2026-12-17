/-
  §8.11, high-band damping of the lifted vector transform.
  A complex lift row `U = (α + iβ)W + (γ + iδ)(W² - 1)` carries a real `W²`-tilt `γ`. Then
  * `abs_exp_sub_one_le`: `|eˣ - 1| ≤ e^{|x|} - 1`;
  * `complex_row_damping`: for `|α| ≤ T`, `|δ| ≤ v₀`,
    `‖E e^U‖ ≤ Z(α) (exp(-c min(β², u₁²)) + e^{|γ|(B²+1)} - 1)`;
  * `damp_add_le`: `e^{-x} + g ≤ exp(-x + g e^{X})` for `0 ≤ x ≤ X`, `g ≥ 0`;
  * `vector_damping`: `‖E e^{ΣUᵢ}‖ ≤ (Π Z(αᵢ)) exp(-c Σ min(βᵢ², u₁²) + e^{c u₁²} Σ gᵢ)`,
    `gᵢ = e^{|γᵢ|(B²+1)} - 1`.
  Together with `sum_min_gram` this damps the joint transform of the lifted statistics on the
  Gram event, for complex frequencies `z = a - 2πiξ` as used in `relative_orthant_of_transforms`.
-/
import SelfNormalized.Section811VectorW6

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr hx])]
    have h1 := Real.add_one_le_exp (-x)
    have h2 := Real.add_one_le_exp x
    linarith

def cRow (α β γ δ w : ℝ) : ℂ :=
  Complex.exp (((α : ℂ) + β * I) * w + ((γ : ℂ) + δ * I) * ((w : ℂ) ^ 2 - 1))

theorem cRow_split (α β γ δ w : ℝ) :
    cRow α β γ δ w = ((Real.exp (α * w) : ℂ) * Complex.exp ((qPhase β δ w : ℂ) * I)) *
        Complex.exp (-(δ : ℂ) * I) +
      ((Real.exp (α * w) : ℂ) * Complex.exp ((qPhase β δ w : ℂ) * I)) *
        Complex.exp (-(δ : ℂ) * I) * ((Real.exp (γ * (w ^ 2 - 1)) - 1 : ℝ) : ℂ) := by
  unfold cRow qPhase
  have : ∀ X Y Z E : ℂ, X * Y * Z + X * Y * Z * (E - 1) = X * Y * Z * E := fun _ _ _ _ => by ring
  push_cast
  rw [this, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

theorem complex_row_damping {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) {T c v₀ u₁ : ℝ}
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ, |v| ≤ v₀ →
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {α β γ δ : ℝ} (hα : |α| ≤ T) (hδ : |δ| ≤ v₀) :
    ‖∫ w, cRow α β γ δ w ∂(ν : Measure ℝ)‖ ≤
      tiltNorm ν α * (Real.exp (-(c * min (β ^ 2) (u₁ ^ 2))) +
        (Real.exp (|γ| * (B ^ 2 + 1)) - 1)) := by
  set A : ℝ → ℂ := fun w => (Real.exp (α * w) : ℂ) * Complex.exp ((qPhase β δ w : ℂ) * I)
  have Am : Measurable A := by simp only [A, qPhase]; fun_prop
  have nA : ∀ w, ‖A w‖ = Real.exp (α * w) := fun w => by
    simp only [A]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  set e : ℂ := Complex.exp (-(δ : ℂ) * I)
  have ne : ‖e‖ = 1 := by
    simp only [e]; rw [Complex.norm_exp]; simp
  have Aint : Integrable (fun w => A w * e) (ν : Measure ℝ) := by
    refine (exp_tilt_integrable weights α).mono' (Am.mul_const _).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [norm_mul, nA, ne, mul_one]
  set g := Real.exp (|γ| * (B ^ 2 + 1)) - 1
  have Eb : ∀ w, |w| ≤ B → |Real.exp (γ * (w ^ 2 - 1)) - 1| ≤ g := fun w hw => by
    refine (abs_exp_sub_one_le _).trans ?_
    have : |γ * (w ^ 2 - 1)| ≤ |γ| * (B ^ 2 + 1) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have : w ^ 2 ≤ B ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg w) hw 2; rwa [sq_abs] at this
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg w]
    simp only [g]; linarith [Real.exp_le_exp.mpr this]
  have Cm : Measurable (cRow α β γ δ) := by unfold cRow; fun_prop
  have Cint : Integrable (cRow α β γ δ) (ν : Measure ℝ) := by
    refine (integrable_const (Real.exp (|α| * B) * (1 + g))).mono' Cm.aestronglyMeasurable
      ((weight_support weights).mono fun w hw => ?_)
    rw [cRow_split]
    show ‖A w * e + A w * e * ((Real.exp (γ * (w ^ 2 - 1)) - 1 : ℝ) : ℂ)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have k1 : ‖A w * e‖ = ‖A w‖ := by rw [norm_mul, ne, mul_one]
    rw [norm_mul (A w * e), k1, Complex.norm_real, Real.norm_eq_abs]
    have hAw : ‖A w‖ ≤ Real.exp (|α| * B) := by
      rw [nA]; apply Real.exp_le_exp.mpr
      calc α * w ≤ |α * w| := le_abs_self _
        _ = |α| * |w| := abs_mul _ _
        _ ≤ |α| * B := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    have := Eb w hw
    have h1 := mul_le_mul hAw this (abs_nonneg _) (Real.exp_pos _).le
    linarith
  have hsplit : ∫ w, cRow α β γ δ w ∂(ν : Measure ℝ) =
      quadCF ν α β δ * e + ∫ w, (cRow α β γ δ w - A w * e) ∂(ν : Measure ℝ) := by
    rw [integral_sub Cint Aint, integral_mul_const]
    unfold quadCF; simp only [A]; ring
  have hdiff : ‖∫ w, (cRow α β γ δ w - A w * e) ∂(ν : Measure ℝ)‖ ≤ tiltNorm ν α * g := by
    unfold tiltNorm
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((exp_tilt_integrable weights α).mul_const _)
      ((weight_support weights).mono fun w hw => ?_)
    rw [cRow_split]
    change ‖A w * e + A w * e * _ - A w * e‖ ≤ _
    rw [add_sub_cancel_left, norm_mul, norm_mul, ne, mul_one, nA, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Eb w hw) (Real.exp_pos _).le
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, ne, mul_one, mul_add]
  exact add_le_add (hdamp α hα β δ hδ) hdiff

theorem damp_add_le {x X g : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hg : 0 ≤ g) :
    Real.exp (-x) + g ≤ Real.exp (-x + g * Real.exp X) := by
  rw [Real.exp_add]
  have h1 : Real.exp (-x) * (1 + g * Real.exp X) ≤ Real.exp (-x) * Real.exp (g * Real.exp X) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (g * Real.exp X)])
      (Real.exp_pos _).le
  have h2 : g ≤ Real.exp (-x) * (g * Real.exp X) := by
    have : Real.exp (-x) * Real.exp X ≥ 1 := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    nlinarith
  nlinarith

/-- **Damping of the lifted vector transform.** -/
theorem vector_damping {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) {T c v₀ u₁ : ℝ} (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ, |v| ≤ v₀ →
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {n : ℕ} (α β γ δ : Vec n) (hα : ∀ i, |α i| ≤ T) (hδ : ∀ i, |δ i| ≤ v₀) :
    ‖∫ w, ∏ i, cRow (α i) (β i) (γ i) (δ i) (w i) ∂sample ν n‖ ≤
      (∏ i, tiltNorm ν (α i)) * Real.exp (-(c * ∑ i, min (β i ^ 2) (u₁ ^ 2)) +
        (∑ i, (Real.exp (|γ i| * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2)) := by
  have hprod : ∫ w, ∏ i, cRow (α i) (β i) (γ i) (δ i) (w i) ∂sample ν n =
      ∏ i, ∫ y, cRow (α i) (β i) (γ i) (δ i) y ∂(ν : Measure ℝ) := by
    let ms : ∀ _ : Fin n, MeasureSpace ℝ := fun _ => ⟨(ν : Measure ℝ)⟩
    exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => ℝ)
      (fun i y => cRow (α i) (β i) (γ i) (δ i) y) ms
      (fun _ => inferInstanceAs (SigmaFinite (ν : Measure ℝ)))
  rw [hprod, norm_prod]
  have hg : ∀ i, 0 ≤ Real.exp (|γ i| * (B ^ 2 + 1)) - 1 := fun i => by
    linarith [Real.one_le_exp (by positivity : 0 ≤ |γ i| * (B ^ 2 + 1))]
  calc ∏ i, ‖∫ y, cRow (α i) (β i) (γ i) (δ i) y ∂(ν : Measure ℝ)‖
      ≤ ∏ i, (tiltNorm ν (α i) * Real.exp (-(c * min (β i ^ 2) (u₁ ^ 2)) +
          (Real.exp (|γ i| * (B ^ 2 + 1)) - 1) * Real.exp (c * u₁ ^ 2))) := by
        refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
        refine (complex_row_damping weights hB hdamp (hα i) (hδ i)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (tiltNorm_pos ν _ weights).le
        exact damp_add_le (by positivity) (mul_le_mul_of_nonneg_left (min_le_right _ _) hc) (hg i)
    _ = _ := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul]

/-- The joint transform of the lifted statistics at a complex frequency `z_j = a_j + i b_j`, as a
product of complex lift rows. -/
theorem vector_transform_cRow (ν : ProbabilityMeasure ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (a b : Fin k → ℝ) :
    ∫ w, Complex.exp (∑ j, ((a j : ℂ) + b j * I) * (liftSum (A j) (R j) w : ℂ)) ∂sample ν n =
      ∫ w, ∏ i, cRow (∑ j, a j * A j i) (∑ j, b j * A j i) (∑ j, a j * R j i)
        (∑ j, b j * R j i) (w i) ∂sample ν n := by
  congr 1; funext w
  unfold cRow liftSum
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end Section811
end OrdinaryWildThreeHalves
