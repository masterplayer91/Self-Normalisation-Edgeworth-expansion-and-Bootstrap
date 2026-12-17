/-
  §8.11, the strip bound under the new Cramér condition (M1).
  (M1) For every `ε > 0` there is `ρ < 1` with `‖E e^{i(uW + vW²)}‖ ≤ ρ` whenever `|u| + |v| ≥ ε`.
  * `lift_charFun_eq`: the characteristic function of `X = Σ (aᵢwᵢ + rᵢ(wᵢ² - 1))` is
    `e^{-iξΣr} Π quadCF ν 0 (ξaᵢ) (ξrᵢ)`;
  * `lift_charFun_profile`: under the low-band row damping and (M1),
    `‖φ_X(ξ)‖ ≤ exp(-c S ξ²)` for `|ξ| ≤ Ξ` and `≤ ρ^{|I|}` for `|ξ| > Ξ`;
  * `lift_concentration`: `P(|X - t| ≤ κ) ≤ e^{1/2} (κ/√(2cS) + ρ^{|I|})`.
-/
import SelfNormalized.Section811Concentration

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- **(M1)**: the Cramér condition for the pair `(W, W²)`, in uniform form. -/
def CramerM1 (ν : ProbabilityMeasure ℝ) : Prop :=
  ∀ ε > 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ u v : ℝ, ε ≤ |u| + |v| → ‖quadCF ν 0 u v‖ ≤ ρ

theorem tiltNorm_zero (ν : ProbabilityMeasure ℝ) : tiltNorm ν 0 = 1 := by
  simp [tiltNorm]

/-- The lifted statistic as a measurable function of the multipliers. -/
def liftSum {n : ℕ} (a r : Vec n) (w : Vec n) : ℝ := ∑ i, (a i * w i + r i * (w i ^ 2 - 1))

theorem liftSum_measurable {n : ℕ} (a r : Vec n) : Measurable (liftSum a r) := by
  unfold liftSum; fun_prop

theorem lift_charFun_eq (ν : ProbabilityMeasure ℝ) {n : ℕ} (a r : Vec n) (ξ : ℝ) :
    ∫ w, Complex.exp (ξ * liftSum a r w * I) ∂sample ν n =
      Complex.exp (((-(ξ * ∑ i, r i) : ℝ) : ℂ) * I) *
        ∏ i, quadCF ν 0 (ξ * a i) (ξ * r i) := by
  have h := liftedTransform_eq_prod ν (fun _ => 0) (fun i => ξ * a i) (fun i => ξ * r i)
  simp only at h
  rw [← h, liftedTransform, ← integral_const_mul]
  congr 1; funext w
  simp only [Pi.zero_apply, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  unfold liftSum qPhase
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lift_charFun_profile (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    {n : ℕ} (a r : Vec n) {c v₀ u₁ ρ ε Ξ : ℝ} (hc : 0 < c) (hρ0 : 0 ≤ ρ)
    (hdamp : ∀ u v : ℝ, |v| ≤ v₀ → ‖quadCF ν 0 u v‖ ≤ Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hM1 : ∀ u v : ℝ, ε ≤ |u| + |v| → ‖quadCF ν 0 u v‖ ≤ ρ)
    (hr : ∀ i, Ξ * |r i| ≤ v₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : ∀ i ∈ Is, ε ≤ Ξ * |a i|) (ξ : ℝ) :
    ‖∫ w, Complex.exp (ξ * liftSum a r w * I) ∂sample ν n‖ ≤
      if |ξ| ≤ Ξ then Real.exp (-(c * (∑ i, a i ^ 2) * ξ ^ 2)) else ρ ^ Is.card := by
  rw [lift_charFun_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [norm_prod]
    have one : ∀ i, ‖quadCF ν 0 (ξ * a i) (ξ * r i)‖ ≤ 1 := fun i => by
      have := norm_quadCF_le weights 0 (ξ * a i) (ξ * r i); rwa [tiltNorm_zero] at this
    split_ifs with hξ
    · rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
      have hv : |ξ * r i| ≤ v₀ := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hξ (abs_nonneg _)).trans (hr i)
      refine (hdamp _ _ hv).trans (le_of_eq ?_)
      have hsq : (ξ * a i) ^ 2 ≤ u₁ ^ 2 := by
        have : ξ ^ 2 ≤ Ξ ^ 2 := by
          rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
        calc (ξ * a i) ^ 2 = ξ ^ 2 * a i ^ 2 := by ring
          _ ≤ Ξ ^ 2 * a i ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ ≤ _ := ha i
      rw [min_eq_left hsq]; congr 1; ring
    · push_neg at hξ
      rw [← Finset.prod_mul_prod_compl Is]
      have h1 : ∏ i ∈ Is, ‖quadCF ν 0 (ξ * a i) (ξ * r i)‖ ≤ ρ ^ Is.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i hi => hM1 _ _ ?_
        have : ε ≤ |ξ * a i| := by
          rw [abs_mul]
          exact (hI i hi).trans (mul_le_mul_of_nonneg_right hξ.le (abs_nonneg _))
        linarith [abs_nonneg (ξ * r i)]
      have h2 : ∏ i ∈ Isᶜ, ‖quadCF ν 0 (ξ * a i) (ξ * r i)‖ ≤ 1 :=
        Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => one i
      calc _ ≤ ρ ^ Is.card * 1 :=
            mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => norm_nonneg _) (pow_nonneg hρ0 _)
        _ = _ := mul_one _

/-- **Concentration of the lifted statistic.** -/
theorem lift_concentration (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    {n : ℕ} (a r : Vec n) {c v₀ u₁ ρ ε Ξ : ℝ} (hc : 0 < c) (hρ0 : 0 ≤ ρ)
    (hS : 0 < ∑ i, a i ^ 2)
    (hdamp : ∀ u v : ℝ, |v| ≤ v₀ → ‖quadCF ν 0 u v‖ ≤ Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hM1 : ∀ u v : ℝ, ε ≤ |u| + |v| → ‖quadCF ν 0 u v‖ ≤ ρ)
    (hr : ∀ i, Ξ * |r i| ≤ v₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : ∀ i ∈ Is, ε ≤ Ξ * |a i|) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    (sample ν n).real {w | |liftSum a r w - t| ≤ κ} ≤
      Real.exp (1 / 2) * (κ / Real.sqrt (2 * (c * ∑ i, a i ^ 2)) + ρ ^ Is.card) := by
  set S := ∑ i, a i ^ 2
  set b := c * S
  have hb : 0 < b := mul_pos hc hS
  set g : ℝ → ℝ := fun ξ => if |ξ| ≤ Ξ then Real.exp (-(b * ξ ^ 2)) else ρ ^ Is.card
  have hgauss := integrable_exp_neg_mul_sq (b := κ ^ 2 / 2) (by positivity)
  have hgb := integrable_exp_neg_mul_sq hb
  have gm : Measurable g := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_le (by fun_prop) measurable_const
  have gle : ∀ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.exp (-b * ξ ^ 2) + ρ ^ Is.card * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    have e1 : Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ κ ^ 2 / 2 * ξ ^ 2 := by positivity
      linarith
    have p1 := Real.exp_pos (-(κ ^ 2 / 2) * ξ ^ 2)
    have p2 := Real.exp_pos (-b * ξ ^ 2)
    have p3 : 0 ≤ ρ ^ Is.card := pow_nonneg hρ0 _
    simp only [g]
    split_ifs
    · have : Real.exp (-(b * ξ ^ 2)) = Real.exp (-b * ξ ^ 2) := by ring_nf
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left e1 p2.le]
    · nlinarith
  have gnn : ∀ ξ, 0 ≤ g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    simp only [g]; split_ifs <;> positivity
  have hsum : Integrable (fun ξ : ℝ => Real.exp (-b * ξ ^ 2) +
      ρ ^ Is.card * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) := hgb.add (hgauss.const_mul _)
  have gint : Integrable (fun ξ : ℝ => g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) :=
    hsum.mono' (gm.mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs, abs_of_nonneg (gnn ξ)]; exact gle ξ)
  have main := gauss_concentration_of_bound (sample ν n) (liftSum_measurable a r) hκ t gint
    (fun ξ => lift_charFun_profile ν weights a r hc hρ0 hdamp hM1 hr ha Is hI ξ)
  refine main.trans ?_
  have hint : ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.sqrt (π / b) + ρ ^ Is.card * Real.sqrt (π / (κ ^ 2 / 2)) := by
    refine (integral_mono gint hsum gle).trans (le_of_eq ?_)
    rw [integral_add hgb (hgauss.const_mul _), integral_const_mul, integral_gaussian,
      integral_gaussian]
  have hK : ∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) = Real.sqrt (π / (κ ^ 2 / 2)) :=
    integral_gaussian _
  rw [hK]
  have hKp : 0 < Real.sqrt (π / (κ ^ 2 / 2)) := Real.sqrt_pos.mpr (by positivity)
  calc Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) * ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)
      ≤ Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) *
          (Real.sqrt (π / b) + ρ ^ Is.card * Real.sqrt (π / (κ ^ 2 / 2))) := by gcongr
    _ = Real.exp (1 / 2) * (Real.sqrt (π / b) / Real.sqrt (π / (κ ^ 2 / 2)) + ρ ^ Is.card) := by
          field_simp
          ring
    _ = _ := by
          congr 2
          rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ π / (κ ^ 2 / 2))]
          have : π / b / (π / (κ ^ 2 / 2)) = κ ^ 2 / (2 * b) := by
            field_simp; ring
          rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hκ.le]

/-- **The strip bound for the actual columns, under (M1).** With the natural scale
`s_j = √(D_j/n)`, lift coefficients `a_ij = d_ij/√D_j`, `r_ij = -t d_ij²/(2D_j)`, the gap between
the two sandwich events of `exceed_lift_sandwich` has probability at most
`Σ_{j∈J} [(μ₄-1) Σᵢ d_ij⁴/(D_j² η²) + e^{1/2} (tη²/(2√(2c)) + ρ^{|I_j|})]`. -/
theorem strip_bound {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    {n p : ℕ} (x : Rows n p) (J : Finset (Fin p)) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev x i j ^ 2) {t η c v₀ u₁ ρ ε Ξ : ℝ} (ht : 0 < t) (hη : 0 < η)
    (hc : 0 < c) (hρ0 : 0 ≤ ρ)
    (hdamp : ∀ u v : ℝ, |v| ≤ v₀ → ‖quadCF ν 0 u v‖ ≤ Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hM1 : ∀ u v : ℝ, ε ≤ |u| + |v| → ‖quadCF ν 0 u v‖ ≤ ρ)
    (hr : ∀ j ∈ J, ∀ i, Ξ * |t * dev x i j ^ 2 / (2 * ∑ k, dev x k j ^ 2)| ≤ v₀)
    (ha : ∀ j ∈ J, ∀ i, Ξ ^ 2 * (dev x i j / Real.sqrt (∑ k, dev x k j ^ 2)) ^ 2 ≤ u₁ ^ 2)
    (Is : Fin p → Finset (Fin n))
    (hI : ∀ j ∈ J, ∀ i ∈ Is j, ε ≤ Ξ * |dev x i j / Real.sqrt (∑ k, dev x k j ^ 2)|) :
    (sample ν n).real {w | ∃ j ∈ J,
        |linStat x (fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)) w j -
          t * (1 + quadDev x (fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)) w j / 2)| ≤
        t * quadDev x (fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)) w j ^ 2 / 2} ≤
      ∑ j ∈ J, (((∫ y, y ^ 4 ∂(ν : Measure ℝ)) - 1) *
          ((∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2) / η ^ 2 +
        Real.exp (1 / 2) * (t * η ^ 2 / 2 / Real.sqrt (2 * c) + ρ ^ (Is j).card)) := by
  refine (strip_split (sample ν n) x _ J (η := η) ht.le).trans
    (Finset.sum_le_sum fun j hj => add_le_add (quadDev_tail weights x j hn (hD j) hη) ?_)
  set D := ∑ k, dev x k j ^ 2
  set a : Vec n := fun i => dev x i j / Real.sqrt D
  set r : Vec n := fun i => -t * dev x i j ^ 2 / (2 * D)
  have hS : ∑ i, a i ^ 2 = 1 := by
    have hDp : 0 < D := hD j
    simp only [a, div_pow, ← Finset.sum_div]
    rw [Real.sq_sqrt hDp.le]
    exact div_self hDp.ne'
  have hset : {w : Vec n | |linStat x (fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)) w j -
      t * (1 + quadDev x (fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)) w j / 2)| ≤
        t * η ^ 2 / 2} = {w | |liftSum a r w - t| ≤ t * η ^ 2 / 2} := by
    ext w
    simp only [Set.mem_setOf_eq]
    rw [lift_statistic_eq x w j hn (hD j) t]
    rfl
  rw [hset]
  have hr' : ∀ i, Ξ * |r i| ≤ v₀ := fun i => by
    have := hr j hj i
    simp only [r]
    rwa [neg_mul, neg_div, abs_neg]
  have := lift_concentration ν weights a r hc hρ0 (by rw [hS]; exact one_pos) hdamp hM1 hr'
    (ha j hj) (Is j) (hI j hj) (by positivity : 0 < t * η ^ 2 / 2) t
  rw [hS, mul_one] at this
  exact this

/-- The constants of `strip_bound`, from (M) (`ν ≪ λ`, bounded support) and (M1). -/
theorem strip_constants {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) (hM1 : CramerM1 ν) :
    ∃ c v₀ u₁ ρ : ℝ, 0 < c ∧ 0 < v₀ ∧ 0 < u₁ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ u v : ℝ, |v| ≤ v₀ → ‖quadCF ν 0 u v‖ ≤ Real.exp (-(c * min (u ^ 2) (u₁ ^ 2)))) ∧
      (∀ u v : ℝ, u₁ ≤ |u| + |v| → ‖quadCF ν 0 u v‖ ≤ ρ) := by
  obtain ⟨c, v₀, u₁, hc, hv, hu, hd⟩ := quad_row_damping ν weights hac hB le_rfl
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := hM1 u₁ hu
  refine ⟨c, v₀, u₁, ρ, hc, hv, hu, hρ0, hρ1, fun u v hv' => ?_, hρ⟩
  have := hd 0 (by simp) u v hv'
  rwa [tiltNorm_zero, one_mul] at this

end Section811
end OrdinaryWildThreeHalves
