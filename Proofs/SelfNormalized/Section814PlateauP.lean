/-
  The plateau of the lifted transform with a **fourth-moment (counting) floor**. The row-maximum
  floor `e^{-c g u₁²/M}` of `lift_plateau_envelope` is only polynomially small for truncated
  columns, while the smoothing noise needs super-polynomially small floors. `sum_min_ge4`
  (Paley–Zygmund for a sum of minima) gives
  `Σ min(zᵢ², u₁²) ≥ min(Y/2, u₁² Y²/(4 Σ zᵢ⁴))`, hence the floor `e^{-c u₁² g_A²/(4 Q₄)}` with
  `Q₄ ≥ Σᵢ (Σⱼ A_{ji}²)²` (of order `k²/n`). The whole order-`d` lift chain is restated with a free
  plateau level `P` (`…P_d` versions), ending in `lift_rows_boundP_d`.
-/
import SelfNormalized.Section814Thm42F

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- **Sum of minima from second and fourth moments.** -/
theorem sum_min_ge4 {n : ℕ} (y : Fin n → ℝ) {Y Q U : ℝ} (hy : ∀ i, 0 ≤ y i) (hY : Y ≤ ∑ i, y i)
    (hY0 : 0 ≤ Y) (hQ : ∑ i, y i ^ 2 ≤ Q) (hQ0 : 0 < Q) (hU : 0 ≤ U) :
    min (Y / 2) (U * Y ^ 2 / (4 * Q)) ≤ ∑ i, min (y i) U := by
  classical
  set I := univ.filter fun i => U ≤ y i
  set J := univ.filter fun i => ¬ U ≤ y i
  have hsplit : ∑ i, y i = ∑ i ∈ I, y i + ∑ i ∈ J, y i := (sum_filter_add_sum_filter_not _ _ _).symm
  have hmsplit : ∑ i, min (y i) U = ∑ i ∈ I, min (y i) U + ∑ i ∈ J, min (y i) U :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hJ : ∑ i ∈ J, min (y i) U = ∑ i ∈ J, y i :=
    sum_congr rfl fun i hi => min_eq_left (le_of_lt (not_le.mp (mem_filter.mp hi).2))
  have hI : ∑ i ∈ I, min (y i) U = I.card * U := by
    rw [sum_congr rfl fun i hi => min_eq_right (mem_filter.mp hi).2, sum_const, nsmul_eq_mul]
  have hIn : 0 ≤ ∑ i ∈ I, min (y i) U := sum_nonneg fun i _ => le_min (hy i) hU
  by_cases hcase : Y / 2 ≤ ∑ i ∈ J, y i
  · rw [hmsplit, hJ]; exact (min_le_left _ _).trans (by linarith)
  · push_neg at hcase
    have hIY : Y / 2 ≤ ∑ i ∈ I, y i := by linarith
    -- Cauchy–Schwarz: (Σ_I y)² ≤ |I| Σ_I y² ≤ |I| Q
    have hcs : (∑ i ∈ I, y i) ^ 2 ≤ I.card * ∑ i ∈ I, y i ^ 2 := sq_sum_le_card_mul_sum_sq
    have hsq : ∑ i ∈ I, y i ^ 2 ≤ Q :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun i _ _ => sq_nonneg _).trans hQ
    have hY2 : (Y / 2) ^ 2 ≤ I.card * Q := by
      have h1 : (Y / 2) ^ 2 ≤ (∑ i ∈ I, y i) ^ 2 := pow_le_pow_left₀ (by linarith) hIY 2
      have h2 : (I.card : ℝ) * ∑ i ∈ I, y i ^ 2 ≤ I.card * Q :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      linarith
    have hcard : Y ^ 2 / (4 * Q) ≤ I.card := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have : U * Y ^ 2 / (4 * Q) ≤ I.card * U := by
      rw [mul_div_assoc, mul_comm (I.card : ℝ)]
      exact mul_le_mul_of_nonneg_left hcard hU
    rw [hmsplit, hI]
    have hJn : 0 ≤ ∑ i ∈ J, min (y i) U := sum_nonneg fun i _ => le_min (hy i) hU
    exact (min_le_right _ _).trans (by linarith)

/-- **Plateau from the Gram lower bound and the row fourth moments.** -/
theorem plateau_of_fourth {k n : ℕ} (A : Fin k → Vec n) (gA : ℝ) {u₁ : ℝ}
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2) {Q4 : ℝ} (hQ4 : 0 < Q4)
    (hA4 : ∑ i, (∑ j, A j i ^ 2) ^ 2 ≤ Q4) (ξ : EuclideanSpace ℝ (Fin k)) :
    min (2 * π ^ 2 * gA * ‖ξ‖ ^ 2) (u₁ ^ 2 * gA ^ 2 / (4 * Q4)) ≤
      ∑ i, min ((∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) (u₁ ^ 2) := by
  set z : Fin n → ℝ := fun i => ∑ j, (-(2 * π * ξ j)) * A j i
  have hS0 : 0 ≤ ∑ i, min (z i ^ 2) (u₁ ^ 2) := sum_nonneg fun i _ => le_min (sq_nonneg _) (sq_nonneg _)
  have hnorm : ∑ j, (-(2 * π * ξ j)) ^ 2 = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
    rw [euclid_norm_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hY : 4 * π ^ 2 * gA * ‖ξ‖ ^ 2 ≤ ∑ i, z i ^ 2 := by
    have hx := hgA (fun j => -(2 * π * ξ j))
    rw [hnorm] at hx; simp only [z]; linarith
  by_cases hg : gA ≤ 0
  · have : 2 * π ^ 2 * gA * ‖ξ‖ ^ 2 ≤ 0 := by
      have : 0 ≤ π ^ 2 * ‖ξ‖ ^ 2 := by positivity
      nlinarith
    exact (min_le_left _ _).trans (this.trans hS0)
  push_neg at hg
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : 2 * π ^ 2 * gA * ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by simp
    exact (min_le_left _ _).trans (h0 ▸ hS0)
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hzi : ∀ i, z i ^ 2 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 * ∑ j, A j i ^ 2 := fun i => by
    have e : z i = -(2 * π) * ∑ j, ξ j * A j i := by
      simp only [z]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have h := abs_sum_mul_le ξ (fun j => A j i) (Real.sqrt_nonneg (∑ j, A j i ^ 2))
      (by rw [Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)])
    have h2 : (∑ j, ξ j * A j i) ^ 2 ≤ ‖ξ‖ ^ 2 * ∑ j, A j i ^ 2 := by
      rw [← sq_abs]
      calc |∑ j, ξ j * A j i| ^ 2 ≤ (‖ξ‖ * Real.sqrt (∑ j, A j i ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = ‖ξ‖ ^ 2 * ∑ j, A j i ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)]
    rw [e, mul_pow, neg_sq]
    nlinarith [Real.pi_pos]
  have hQ : ∑ i, (z i ^ 2) ^ 2 ≤ 16 * π ^ 4 * ‖ξ‖ ^ 4 * Q4 := by
    calc ∑ i, (z i ^ 2) ^ 2 ≤ ∑ i, (4 * π ^ 2 * ‖ξ‖ ^ 2 * ∑ j, A j i ^ 2) ^ 2 :=
          sum_le_sum fun i _ => pow_le_pow_left₀ (sq_nonneg _) (hzi i) 2
      _ = 16 * π ^ 4 * ‖ξ‖ ^ 4 * ∑ i, (∑ j, A j i ^ 2) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 16 * π ^ 4 * ‖ξ‖ ^ 4 * Q4 := mul_le_mul_of_nonneg_left hA4 (by positivity)
  have hQp : 0 < 16 * π ^ 4 * ‖ξ‖ ^ 4 * Q4 := by positivity
  have hY0 : 0 ≤ 4 * π ^ 2 * gA * ‖ξ‖ ^ 2 := by positivity
  have hmain := sum_min_ge4 (fun i => z i ^ 2) (fun i => sq_nonneg _) hY hY0 hQ hQp (sq_nonneg u₁)
  refine le_trans ?_ hmain
  apply min_le_min
  · linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : u₁ ^ 2 * gA ^ 2 * (4 * (16 * π ^ 4 * ‖ξ‖ ^ 4 * Q4)) =
        u₁ ^ 2 * (4 * π ^ 2 * gA * ‖ξ‖ ^ 2) ^ 2 * (4 * Q4) := by ring
    rw [this]

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- **Plateau envelope** of the lifted sample transform at every frequency. -/
theorem lift_plateau_envelopeP (weights : weightClass ν B) (hB : 0 ≤ B) {T c u₁ : ℝ} (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) (a : Fin k → ℝ) (hαT : ∀ i, |∑ j, a j * A j i| ≤ T)
    (hα : ∀ i, |∑ j, a j * A j i| * B ≤ 1) {g P : ℝ}
    (ξ : EuclideanSpace ℝ (Fin k))
    (hplat : min (g * ‖ξ‖ ^ 2) P ≤ ∑ i, min ((∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) (u₁ ^ 2)) :
    ‖∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
        (liftVec A R w j : ℂ)) ∂sample ν n‖ ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        ((tiltExcess ν B A R a *
          Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) *
            Real.exp (c * u₁ ^ 2))) *
          (Real.exp (-(c * g * ‖ξ‖ ^ 2)) + Real.exp (-(c * (P))))) := by
  rw [lift_transform_cRow]
  set δ : Fin n → ℝ := fun i => ∑ j, (-(2 * π * ξ j)) * R j i
  have hδ : ∀ i, |δ i| ≤ ∑ l, |δ l| := fun i =>
    Finset.single_le_sum (f := fun l => |δ l|) (fun l _ => abs_nonneg _) (Finset.mem_univ i)
  refine (vector_damping weights hB hc (v₀ := ∑ l, |δ l|)
    (fun t ht u v _ => hdamp t ht u v) _ _ _ _ hαT hδ).trans ?_
  set S := ∑ i, min ((∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) (u₁ ^ 2)
  set Gm := (∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2)
  have hP := prod_tiltNorm_qf weights A R a hα
  have hlow : min (g * ‖ξ‖ ^ 2) P ≤ S := hplat
  have e1 : Real.exp (-(c * S) + Gm) ≤
      Real.exp Gm * (Real.exp (-(c * g * ‖ξ‖ ^ 2)) + Real.exp (-(c * (P)))) := by
    rw [add_comm, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc Real.exp (-(c * S)) ≤ Real.exp (-(c * min (g * ‖ξ‖ ^ 2) (P))) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hlow hc))
      _ ≤ _ := by
          have := exp_neg_min_le (c := c) (a := g * ‖ξ‖ ^ 2) (b := P)
          simpa [mul_assoc] using this
  calc (∏ i, tiltNorm ν (∑ j, a j * A j i)) * Real.exp (-(c * S) + Gm)
      ≤ (Real.exp (qf (liftCov ν A R) a / 2) * tiltExcess ν B A R a) *
          (Real.exp Gm * (Real.exp (-(c * g * ‖ξ‖ ^ 2)) + Real.exp (-(c * (P))))) :=
        mul_le_mul hP e1 (Real.exp_pos _).le (by unfold tiltExcess; positivity)
    _ = _ := by ring

/-- The band error with a free plateau level `P`. -/
def bandError2P_d (ν : ProbabilityMeasure ℝ) (d : ℕ) (θ : ℝ) (B c u₁ : ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (a : Fin k → ℝ) (v : ℝ≥0) (r g lam P β₀ β₁ : ℝ) (b : Fin n → ℝ) : ℝ :=
  (Real.exp (∑ i, b i ^ 3 / 6) * (Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1) + Real.exp (θ * ∑ i, b i ^ 3 / 6) / θ ^ (d + 1)) *
      (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) +
    (tiltExcess ν B A R a *
      Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) *
        Real.exp (c * u₁ ^ 2))) *
      (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
        Real.exp (-(c * (P))) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) +
    (Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d) *
      (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2))

/-- **Frequency integral with the sharp bands.** -/
theorem lift_edge_L1_plateauP_d (weights : weightClass ν B) (hB : 0 ≤ B) {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 ≤ θ) {T c u₁ : ℝ}
    (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) (a : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hαT : ∀ i, |∑ j, a j * A j i| ≤ T) (hα : ∀ i, |∑ j, a j * A j i| * B ≤ 1)
    {r g lam P β₀ β₁ : ℝ} (hr : 0 ≤ r) (hg : 0 < c * g) (hlam : 0 < lam)
    (h0 : 0 ≤ β₀) (h1 : 0 ≤ β₁)
    (b : Fin n → ℝ) (hb : ∀ i, b i ≤ 1 / 4) (hsmall : (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1)
    (hsb : ∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r → ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ b i)
    (hlin : ∀ ξ : EuclideanSpace ℝ (Fin k), ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ β₀ + β₁ * ‖ξ‖)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x)
    (hplat : ∀ ξ : EuclideanSpace ℝ (Fin k),
      min (g * ‖ξ‖ ^ 2) P ≤ ∑ i, min ((∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) (u₁ ^ 2)) :
    ∫ ξ : EuclideanSpace ℝ (Fin k),
        ‖(∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
            (liftVec A R w j : ℂ)) ∂sample ν n) -
          ∫ x, (edgeρd ν d x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
            (gaussVec ν A R x j : ℂ))
            ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ *
        Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        bandError2P_d ν d θ B c u₁ A R a v r g lam P β₀ β₁ b := by
  have hv' : (0 : ℝ) < 2 * π ^ 2 * v := by
    have : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.mp h.symm))
    positivity
  have hl' : 0 < π ^ 2 * lam := by positivity
  set Km := tiltExcess ν B A R a *
    Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2))
  set Ke := Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d
  have hKm : 0 ≤ Km := by unfold Km tiltExcess; positivity
  have hKe : 0 ≤ Ke := by unfold Ke; positivity
  set G : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ => Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))
  set F : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ =>
    Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) + Km * Real.exp (-(c * P)) +
      Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2))
  have hGi : Integrable G := gauss_euclid_integrable hv'
  have midG : Integrable (fun ξ : EuclideanSpace ℝ (Fin k) =>
      Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ) :=
    ((gauss_euclid_integrable hg).const_mul Km).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (gauss_le_one ξ))
  have plG : Integrable (fun ξ : EuclideanSpace ℝ (Fin k) => Km * Real.exp (-(c * P)) * G ξ) :=
    hGi.const_mul _
  have edgG : Integrable (fun ξ : EuclideanSpace ℝ (Fin k) =>
      Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2)) * G ξ) :=
    ((gauss_euclid_integrable hl').const_mul Ke).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (gauss_le_one ξ))
  have FG : ∀ ξ, F ξ * G ξ = Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ +
      Km * Real.exp (-(c * P)) * G ξ + Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2)) * G ξ :=
    fun ξ => by simp only [F]; ring
  have FGi : Integrable (fun ξ => F ξ * G ξ) := by
    simp_rw [FG]; exact (midG.add plG).add edgG
  refine (lift_edge_L1_sharp_d weights hB hd hθ A R a hv hlam hqf b hb hsmall hsb F FGi.integrableOn
    (fun ξ _ => ?_)).trans ?_
  · have hE := edge_envelope_d weights hB hd A R a hlam h0 h1 hqf ξ (hlin ξ)
    have hT1 := lift_plateau_envelopeP weights hB hc hdamp A R a hαT hα ξ (hplat ξ)
    calc _ ≤ Real.exp (qf (liftCov ν A R) a / 2) * (Km * (Real.exp (-(c * g * ‖ξ‖ ^ 2)) +
            Real.exp (-(c * P)))) +
          Real.exp (qf (liftCov ν A R) a / 2) * (Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2))) :=
          add_le_add hT1 hE
      _ = _ := by simp only [F]; ring
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    unfold bandError2P_d
    rw [add_assoc]
    refine add_le_add_left (?_ : _ ≤ _) _
    change _ ≤ Km * (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
        Real.exp (-(c * P)) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) +
      Ke * (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2))
    have e : ∫ ξ in (Metric.closedBall 0 r)ᶜ, F ξ * G ξ =
        (∫ ξ in (Metric.closedBall 0 r)ᶜ, Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ) +
        (∫ ξ in (Metric.closedBall 0 r)ᶜ, Km * Real.exp (-(c * P)) * G ξ) +
        ∫ ξ in (Metric.closedBall 0 r)ᶜ, Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2)) * G ξ := by
      simp_rw [FG]
      have hab : IntegrableOn (fun ξ => Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ +
          Km * Real.exp (-(c * P)) * G ξ) (Metric.closedBall 0 r)ᶜ := (midG.add plG).integrableOn
      rw [integral_add hab edgG.integrableOn, integral_add midG.integrableOn plG.integrableOn]
    rw [e]
    have b1 : ∫ ξ in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)ᶜ,
        Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ ≤
        Km * (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2)) :=
      tail_mul_smoothing (k := k) (v := v) hg hKm hr
    have b3 : ∫ ξ in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)ᶜ,
        Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2)) * G ξ ≤
        Ke * (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2)) :=
      tail_mul_smoothing (k := k) (v := v) hl' hKe hr
    have b2 : ∫ ξ in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)ᶜ,
        Km * Real.exp (-(c * P)) * G ξ ≤
        Km * (Real.exp (-(c * P)) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) := by
      refine (setIntegral_le_integral plG (ae_of_all _ fun ξ => by positivity)).trans (le_of_eq ?_)
      rw [integral_const_mul, gauss_euclid_integral hv']; ring
    have : Km * (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2)) +
        Km * (Real.exp (-(c * P)) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) =
        Km * (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
          Real.exp (-(c * P)) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) := by ring
    linarith

/-- The sharp band hypotheses at one tilt `a`, with error at most `ε`. -/
def BandHyp2P_d (ν : ProbabilityMeasure ℝ) (d : ℕ) (θ : ℝ) (B T c u₁ : ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (v : ℝ≥0) (ε : ℝ) (a : Fin k → ℝ) : Prop :=
  (∀ i, |∑ j, a j * A j i| ≤ T) ∧ (∀ i, |∑ j, a j * A j i| * B ≤ 1) ∧
  ∃ (r g lam P β₀ β₁ : ℝ) (b : Fin n → ℝ), 0 ≤ r ∧ 0 < c * g ∧ 0 < lam ∧
    0 ≤ β₀ ∧ 0 ≤ β₁ ∧ (∀ i, b i ≤ 1 / 4) ∧ (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1 ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r → ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ b i) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k), ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ β₀ + β₁ * ‖ξ‖) ∧
    (∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k),
      min (g * ‖ξ‖ ^ 2) P ≤ ∑ i, min ((∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) (u₁ ^ 2)) ∧
    bandError2P_d ν d θ B c u₁ A R a v r g lam P β₀ β₁ b ≤ ε

open SelfNormalized.GaussianOrthant in
/-- **Smoothed orthant comparison with the sharp bands.** -/
theorem lift_edge_orthant2P_d (weights : weightClass ν B) (hB : 0 ≤ B) {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 ≤ θ) {T c u₁ : ℝ}
    (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) {v : ℝ≥0} (hv : v ≠ 0)
    (Rm H : Matrix (Fin k) (Fin k) ℝ) (rs : ∀ i j, Rm i j = Rm j i) (hs : ∀ i j, H i j = H j i)
    (hinv : H * Rm = 1) {cH BH KR κR : ℝ} (hcH : 0 < cH) (hBH : 0 ≤ BH) (hKR : 0 ≤ KR)
    (hκR : 0 < κR)
    (hlo : ∀ z, cH * (∑ i, (z i) ^ 2) ≤ bil H z z) (hhi : ∀ z, bil H z z ≤ BH * (∑ i, (z i) ^ 2))
    (hr : ∀ z, bil Rm z z ≤ KR * (∑ i, (z i) ^ 2))
    (hrlo : ∀ z, κR * (∑ i, (z i) ^ 2) ≤ bil Rm z z)
    (t : Vec k) (h ε : ℝ) (ht : ∀ i, |t i| ≤ h) (hε : 0 ≤ ε)
    (hRQ : ∀ a, bil Rm a a = qf (liftCov ν A R) a + v * ∑ j, a j ^ 2)
    (hband : ∀ a : Fin k → ℝ,
      (∑ i, (a i) ^ 2) ≤ 2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      BandHyp2P_d ν d θ B T c u₁ A R v ε a) :
    |(∫ y in orthant t, smDens (sample ν n) (fun _ => (1 : ℝ)) (liftVec A R) v y) -
        (∫ y in orthant t, smDens (Measure.pi fun _ : Fin n =>
          (gaussianReal 0 1).prod (gaussianReal 0 1)) (edgeρd ν d) (gaussVec ν A R) v y)| ≤
      ε * (2 * Real.exp (KR / 2) * Real.exp (1 + BH / 2) * Real.sqrt (π / (cH / 2))) ^ k *
        gaussianOrthantMass H t := by
  have h₁ : ∀ a : Fin k → ℝ, Integrable (fun w => |(fun _ => (1 : ℝ)) w| *
      ∏ j, Real.exp (a j * liftVec A R w j)) (sample ν n) := fun a => by
    simpa using liftVec_exp_integrable weights A R a
  refine smoothed_orthant_of_L1 (sample ν n) _ (fun _ => (1 : ℝ)) measurable_const
    (integrable_const _) (liftVec A R) (liftVec_measurable A R) (edgeρd ν d) (edgeρd_measurable ν d)
    (edgeρd_integrable d) (gaussVec ν A R) (gaussVec_measurable ν A R) hv Rm H rs hs hinv hcH hBH hKR
    hκR hlo hhi hr hrlo t h ε ht hε (qf (liftCov ν A R)) hRQ (fun a _ => h₁ a)
    (fun a _ => edge_exp_integrable_d d A R a)
    (fun a _ => transform_diff_L1 _ _ _ measurable_const _ (liftVec_measurable A R) _
      (edgeρd_measurable ν d) _ (gaussVec_measurable ν A R) hv a (h₁ a) (edge_exp_integrable_d d A R a))
    (fun a ha => ?_)
  obtain ⟨hαT, hα, r, g, lam, P, β₀, β₁, b, hr0, hg, hlam, h0, h1, hb, hsmall, hsb, hlin,
    hqf, hplat, hε'⟩ := hband a ha
  refine (lift_edge_L1_plateauP_d weights hB hd hθ hc hdamp A R a hv hαT hα hr0 hg hlam h0 h1 b hb
    hsmall hsb hlin hqf hplat).trans ?_
  exact mul_le_mul_of_nonneg_left hε' (Real.exp_pos _).le

open SelfNormalized.GaussianOrthant in
/-- **Lemma 8.11.2, one intersection, noise removed, sharp bands.** -/
theorem lift_edge_unsmoothed2P_d (weights : weightClass ν B) (hB : 0 ≤ B) {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 ≤ θ) {T c u₁ : ℝ}
    (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) {v : ℝ≥0} (hv : v ≠ 0)
    (Rm H : Matrix (Fin k) (Fin k) ℝ) (rs : ∀ i j, Rm i j = Rm j i) (hs : ∀ i j, H i j = H j i)
    (hinv : H * Rm = 1) {cH BH KR κR : ℝ} (hcH : 0 < cH) (hBH : 0 ≤ BH) (hKR : 0 ≤ KR)
    (hκR : 0 < κR)
    (hlo : ∀ z, cH * (∑ i, (z i) ^ 2) ≤ bil H z z) (hhi : ∀ z, bil H z z ≤ BH * (∑ i, (z i) ^ 2))
    (hr : ∀ z, bil Rm z z ≤ KR * (∑ i, (z i) ^ 2))
    (hrlo : ∀ z, κR * (∑ i, (z i) ^ 2) ≤ bil Rm z z)
    (t : Vec k) (h ε : ℝ) (ht : ∀ i, |t i| ≤ h) (hε : 0 ≤ ε)
    (hRQ : ∀ a, bil Rm a a = qf (liftCov ν A R) a + v * ∑ j, a j ^ 2)
    (hband : ∀ a : Fin k → ℝ,
      (∑ i, (a i) ^ 2) ≤ 2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      BandHyp2P_d ν d θ B T c u₁ A R v ε a)
    (hC : ∀ j, 0 < liftCov ν A R j j) {δs : ℝ} (hδs : 0 < δs) :
    |(sample ν n).real (liftVec A R ⁻¹' orthant t) -
        ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρd ν d x
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      ε * (2 * Real.exp (KR / 2) * Real.exp (1 + BH / 2) * Real.sqrt (π / (cH / 2))) ^ k *
          gaussianOrthantMass H t +
        (Real.sqrt (∑ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ δs}) +
          k * (v / δs ^ 2)) +
        Real.sqrt (∫ x, edgeρd ν d x ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) *
          (Real.sqrt (∑ j, 2 * δs / Real.sqrt (2 * π * liftCov ν A R j j)) + k * (v / δs ^ 2)) := by
  set P₂ := Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)) := inferInstance
  haveI : IsProbabilityMeasure P₂ := Measure.pi.instIsProbabilityMeasure _
  have hsm := lift_edge_orthant2P_d weights hB hd hθ hc hdamp A R hv Rm H rs hs hinv hcH hBH hKR hκR
    hlo hhi hr hrlo t h ε ht hε hRQ hband
  have n1 := noise_removal (sample ν n) (fun _ => (1 : ℝ)) measurable_const (memLp_const 1)
    (liftVec A R) (liftVec_measurable A R) hv t hδs
  have n2 := noise_removal P₂ (edgeρd ν d) (edgeρd_measurable ν d) (edgeρd_memLp d) (gaussVec ν A R)
    (gaussVec_measurable ν A R) hv t hδs
  have e1 : ∫ _ in liftVec A R ⁻¹' orthant t, (1 : ℝ) ∂sample ν n =
      (sample ν n).real (liftVec A R ⁻¹' orthant t) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [e1] at n1
  simp only [one_pow, integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one,
    Real.sqrt_one, one_mul] at n1
  have strip2 : ∑ j, P₂.real {x | |gaussVec ν A R x j - t j| ≤ δs} ≤
      ∑ j, 2 * δs / Real.sqrt (2 * π * liftCov ν A R j j) :=
    Finset.sum_le_sum fun j _ => gaussVec_strip weights hB A R j (hC j) (t j) hδs.le
  have n2' := n2.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Real.sqrt_le_sqrt strip2) _) (Real.sqrt_nonneg _))
  set a := (sample ν n).real (liftVec A R ⁻¹' orthant t)
  set a' := ∫ y in orthant t, smDens (sample ν n) (fun _ => (1 : ℝ)) (liftVec A R) v y
  set b' := ∫ y in orthant t, smDens P₂ (edgeρd ν d) (gaussVec ν A R) v y
  set b := ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρd ν d x ∂P₂
  calc |a - b| = |(a - a') + (a' - b') + (b' - b)| := by ring_nf
    _ ≤ |a - a'| + |a' - b'| + |b' - b| := abs_add_three _ _ _
    _ ≤ _ := by
        rw [abs_sub_comm b' b]
        linarith


/-- **Per-row sharp band hypotheses.** The low-band weights are the row sizes
`bᵢ = (s + 2πr)(ρ_{A,i}B + ρ_{R,i}(B²+1))`, so `Σ bᵢ⁴` is governed by the fourth moments of the
coefficient rows instead of their maxima. -/
theorem bandHyp2P_of_rows_d (hB : 0 ≤ B) {T c u₁ : ℝ} {k n : ℕ} (A R : Fin k → Vec n)
    (v : ℝ≥0) (ε : ℝ) (a : Fin k → ℝ) {s ρA ρR gA lam r : ℝ} (ρAi ρRi : Fin n → ℝ)
    (hs : 0 ≤ s) (hρA : 0 < ρA) (hρR : 0 ≤ ρR) (hρAi : ∀ i, 0 ≤ ρAi i) (hρRi : ∀ i, 0 ≤ ρRi i)
    (ha : ∑ j, a j ^ 2 ≤ s ^ 2)
    (hA : ∀ i, ∑ j, A j i ^ 2 ≤ ρA ^ 2) (hR : ∀ i, ∑ j, R j i ^ 2 ≤ ρR ^ 2)
    (hAi : ∀ i, ∑ j, A j i ^ 2 ≤ ρAi i ^ 2) (hRi : ∀ i, ∑ j, R j i ^ 2 ≤ ρRi i ^ 2)
    (hT : s * ρA ≤ T) (hsB : s * ρA * B ≤ 1)
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2)
    (hcg : 0 < c * (2 * π ^ 2 * gA)) (hlam : 0 < lam)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x) (hr : 0 ≤ r)
    {Q4 : ℝ} (hQ4 : 0 < Q4) (hA4 : ∑ i, (∑ j, A j i ^ 2) ^ 2 ≤ Q4)
    (hb : ∀ i, (s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1)) ≤ 1 / 4)
    (hsmall : (∑ i, ((s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1))) ^ 3) / 6 +
      ∑ i, ((s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1))) ^ 4 ≤ 1)
    (herr : bandError2P_d ν d θ B c u₁ A R a v r (2 * π ^ 2 * gA) lam (u₁ ^ 2 * gA ^ 2 / (4 * Q4))
      (s * ρA * B + s * ρR * (B ^ 2 + 1)) (2 * π * (ρA * B + ρR * (B ^ 2 + 1)))
      (fun i => (s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1))) ≤ ε) :
    BandHyp2P_d ν d θ B T c u₁ A R v ε a := by
  set β₀ := s * ρA * B + s * ρR * (B ^ 2 + 1)
  set β₁ := 2 * π * (ρA * B + ρR * (B ^ 2 + 1))
  have hα : ∀ i, |∑ j, a j * A j i| ≤ s * ρA := fun i => abs_sum_mul_le_vec a _ hs hρA.le ha (hA i)
  have hγ : ∀ i, |∑ j, a j * R j i| ≤ s * ρR := fun i => abs_sum_mul_le_vec a _ hs hρR ha (hR i)
  have hlin : ∀ ξ : EuclideanSpace ℝ (Fin k), ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ β₀ + β₁ * ‖ξ‖ := by
    intro ξ i
    have e1 := (norm_zsum_le a ξ _ hρA.le (hA i)).trans (add_le_add_right (hα i) _)
    have e2 := (norm_zsum_le a ξ _ hρR (hR i)).trans (add_le_add_right (hγ i) _)
    have := add_le_add (mul_le_mul_of_nonneg_right e1 hB)
      (mul_le_mul_of_nonneg_right e2 (by positivity : (0 : ℝ) ≤ B ^ 2 + 1))
    refine this.trans (le_of_eq ?_)
    simp only [β₀, β₁]; ring
  have hrow_b : ∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r → ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤
      (s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1)) := by
    intro ξ hξ i
    have hαi := abs_sum_mul_le_vec a _ hs (hρAi i) ha (hAi i)
    have hγi := abs_sum_mul_le_vec a _ hs (hρRi i) ha (hRi i)
    have e1 := (norm_zsum_le a ξ _ (hρAi i) (hAi i)).trans (add_le_add hαi
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ (hρAi i)) (by positivity)))
    have e2 := (norm_zsum_le a ξ _ (hρRi i) (hRi i)).trans (add_le_add hγi
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ (hρRi i)) (by positivity)))
    have := add_le_add (mul_le_mul_of_nonneg_right e1 hB)
      (mul_le_mul_of_nonneg_right e2 (by positivity : (0 : ℝ) ≤ B ^ 2 + 1))
    refine this.trans (le_of_eq ?_)
    ring
  have h0 : 0 ≤ β₀ := by positivity
  have h1 : 0 ≤ β₁ := by positivity
  refine ⟨fun i => (hα i).trans hT, fun i => (mul_le_mul_of_nonneg_right (hα i) hB).trans hsB,
    r, 2 * π ^ 2 * gA, lam, u₁ ^ 2 * gA ^ 2 / (4 * Q4), β₀, β₁,
    fun i => (s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1)), hr, hcg, hlam,
    h0, h1, hb, hsmall, hrow_b, hlin, hqf, fun ξ => plateau_of_fourth A gA hgA hQ4 hA4 ξ, herr⟩

/-- The uniform-in-tilt sharp band error (tilt radius `s`, per-row sizes `ρ_{A,i}`, `ρ_{R,i}`). -/
def bandErrorUP_d (ν : ProbabilityMeasure ℝ) (d : ℕ) (θ : ℝ) (B c u₁ : ℝ) {k n : ℕ} (v : ℝ≥0) (s r g lam P β₀ β₁ : ℝ)
    (ρAi ρRi b : Fin n → ℝ) : ℝ :=
  (Real.exp (∑ i, b i ^ 3 / 6) * (Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1) + Real.exp (θ * ∑ i, b i ^ 3 / 6) / θ ^ (d + 1)) *
      (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) +
    (Real.exp (∑ i, (s * ρAi i * (s * ρRi i) * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| +
        2 / 9 * (s * ρAi i) ^ 3 * B ^ 3)) *
      Real.exp ((∑ i, (Real.exp (s * ρRi i * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2))) *
      (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
        Real.exp (-(c * (P))) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) +
    (Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d) *
      (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2))

theorem bandError2P_le_U_d {k n : ℕ} (A R : Fin k → Vec n) (a : Fin k → ℝ) (v : ℝ≥0)
    {c u₁ s r g lam P β₀ β₁ : ℝ} (ρAi ρRi b : Fin n → ℝ) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hρAi : ∀ i, 0 ≤ ρAi i) (hρRi : ∀ i, 0 ≤ ρRi i) (ha : ∑ j, a j ^ 2 ≤ s ^ 2)
    (hAi : ∀ i, ∑ j, A j i ^ 2 ≤ ρAi i ^ 2) (hRi : ∀ i, ∑ j, R j i ^ 2 ≤ ρRi i ^ 2)
    (hcg : 0 ≤ c * g) :
    bandError2P_d ν d θ B c u₁ A R a v r g lam P β₀ β₁ b ≤
      bandErrorUP_d ν d θ B c u₁ (k := k) v s r g lam P β₀ β₁ ρAi ρRi b := by
  unfold bandError2P_d bandErrorUP_d
  have hα : ∀ i, |∑ j, a j * A j i| ≤ s * ρAi i := fun i => abs_sum_mul_le_vec a _ hs (hρAi i) ha (hAi i)
  have hγ : ∀ i, |∑ j, a j * R j i| ≤ s * ρRi i := fun i => abs_sum_mul_le_vec a _ hs (hρRi i) ha (hRi i)
  have hTE : tiltExcess ν B A R a ≤ Real.exp (∑ i, (s * ρAi i * (s * ρRi i) *
      |∫ w, w ^ 3 ∂(ν : Measure ℝ)| + 2 / 9 * (s * ρAi i) ^ 3 * B ^ 3)) := by
    unfold tiltExcess
    refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ => add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul (hα i) (hγ i) (abs_nonneg _) (by
        have := hρAi i; positivity)) (abs_nonneg _)
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hα i) 3) (by norm_num)) (by positivity)
  have hE : Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) *
      Real.exp (c * u₁ ^ 2)) ≤
      Real.exp ((∑ i, (Real.exp (s * ρRi i * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_)
      (Real.exp_pos _).le)
    have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hγ i) (by positivity : (0:ℝ) ≤ B ^ 2 + 1))
    linarith
  have hK : 0 ≤ Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
      Real.exp (-(c * (P))) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2) := by
    have h1 : 0 ≤ (π / (c * g / 2)) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by linarith)) _
    have h2 : 0 ≤ (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by positivity)) _
    positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul hTE hE (Real.exp_pos _).le (Real.exp_pos _).le) hK
  linarith

open SelfNormalized.GaussianOrthant in
/-- **Lemma 8.11.2 for one intersection from the row data** (the conditional Edgeworth lift with
an explicit error): tilt radius `S² = 2((B_H/κ_R) k h² + k)`. -/
theorem lift_rows_boundP_d (weights : weightClass ν B) (hB : 0 ≤ B) {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 ≤ θ) {T c u₁ : ℝ} (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) {v : ℝ≥0} (hv : v ≠ 0)
    (Rm H : Matrix (Fin k) (Fin k) ℝ) (rs : ∀ i j, Rm i j = Rm j i) (hs : ∀ i j, H i j = H j i)
    (hinv : H * Rm = 1) {cH BH KR κR : ℝ} (hcH : 0 < cH) (hBH : 0 ≤ BH) (hKR : 0 ≤ KR)
    (hκR : 0 < κR)
    (hlo : ∀ z, cH * (∑ i, (z i) ^ 2) ≤ bil H z z) (hhi : ∀ z, bil H z z ≤ BH * (∑ i, (z i) ^ 2))
    (hr : ∀ z, bil Rm z z ≤ KR * (∑ i, (z i) ^ 2))
    (hrlo : ∀ z, κR * (∑ i, (z i) ^ 2) ≤ bil Rm z z)
    (t : Vec k) (h : ℝ) (ht : ∀ i, |t i| ≤ h)
    (hRQ : ∀ a, bil Rm a a = qf (liftCov ν A R) a + v * ∑ j, a j ^ 2)
    (hC : ∀ j, 0 < liftCov ν A R j j) {δs : ℝ} (hδs : 0 < δs)
    {ρA ρR gA lam r : ℝ} (ρAi ρRi : Fin n → ℝ)
    (hρA : 0 < ρA) (hρR : 0 ≤ ρR) (hρAi : ∀ i, 0 ≤ ρAi i) (hρRi : ∀ i, 0 ≤ ρRi i)
    (hA : ∀ i, ∑ j, A j i ^ 2 ≤ ρA ^ 2) (hR : ∀ i, ∑ j, R j i ^ 2 ≤ ρR ^ 2)
    (hAi : ∀ i, ∑ j, A j i ^ 2 ≤ ρAi i ^ 2) (hRi : ∀ i, ∑ j, R j i ^ 2 ≤ ρRi i ^ 2)
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2)
    (hcg : 0 < c * (2 * π ^ 2 * gA)) (hlam : 0 < lam)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x) (hr0 : 0 ≤ r)
    {Q4 : ℝ} (hQ4 : 0 < Q4) (hA4 : ∑ i, (∑ j, A j i ^ 2) ^ 2 ≤ Q4) :
    let S := Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ)))
    let b := fun i => (S + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1))
    S * ρA ≤ T → S * ρA * B ≤ 1 → (∀ i, b i ≤ 1 / 4) →
    (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1 →
    |(sample ν n).real (liftVec A R ⁻¹' orthant t) -
        ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρd ν d x
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      bandErrorUP_d ν d θ B c u₁ (k := k) v S r (2 * π ^ 2 * gA) lam (u₁ ^ 2 * gA ^ 2 / (4 * Q4))
          (S * ρA * B + S * ρR * (B ^ 2 + 1)) (2 * π * (ρA * B + ρR * (B ^ 2 + 1))) ρAi ρRi b *
          (2 * Real.exp (KR / 2) * Real.exp (1 + BH / 2) * Real.sqrt (π / (cH / 2))) ^ k *
          gaussianOrthantMass H t +
        (Real.sqrt (∑ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ δs}) +
          k * (v / δs ^ 2)) +
        Real.sqrt (∫ x, edgeρd ν d x ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) *
          (Real.sqrt (∑ j, 2 * δs / Real.sqrt (2 * π * liftCov ν A R j j)) + k * (v / δs ^ 2)) := by
  intro S b hT hsB hb hsmall
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hε : 0 ≤ bandErrorUP_d ν d θ B c u₁ (k := k) v S r (2 * π ^ 2 * gA) lam (u₁ ^ 2 * gA ^ 2 / (4 * Q4))
      (S * ρA * B + S * ρR * (B ^ 2 + 1)) (2 * π * (ρA * B + ρR * (B ^ 2 + 1))) ρAi ρRi b := by
    have hb0 : ∀ i, 0 ≤ b i := fun i => by
      have := hρAi i; have := hρRi i; simp only [b]; positivity
    have h4 : 0 ≤ ∑ i, b i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
    have h3 : 0 ≤ ∑ i, b i ^ 3 := Finset.sum_nonneg fun i _ => pow_nonneg (hb0 i) 3
    have p1 : 0 ≤ (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by positivity)) _
    have p2 : 0 ≤ (π / (c * (2 * π ^ 2 * gA) / 2)) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by linarith)) _
    have p3 : 0 ≤ (π / (2 * π ^ 2 * (v : ℝ))) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by positivity)) _
    have p4 : 0 ≤ (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by positivity)) _
    have e0 := errd_nonneg (d := d) hθ b
    unfold bandErrorUP_d
    refine add_nonneg (add_nonneg (mul_nonneg e0 p1) (by positivity)) (by positivity)
  refine lift_edge_unsmoothed2P_d weights hB hd hθ hc hdamp A R hv Rm H rs hs hinv hcH hBH hKR hκR hlo hhi
    hr hrlo t h _ ht hε hRQ (fun a ha => ?_) hC hδs
  have ha' : ∑ j, a j ^ 2 ≤ S ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; exact ha
  exact bandHyp2P_of_rows_d hB A R v _ a ρAi ρRi hS0 hρA hρR hρAi hρRi ha' hA hR hAi hRi hT hsB hgA
    hcg hlam hqf hr0 hQ4 hA4 hb hsmall
    (bandError2P_le_U_d A R a v ρAi ρRi b hB hS0 hρAi hρRi ha' hAi hRi hcg.le)

end Section811
end OrdinaryWildThreeHalves
