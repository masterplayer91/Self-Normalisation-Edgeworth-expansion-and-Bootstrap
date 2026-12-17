/-
  Building the per-intersection lift hypotheses `LiftRowsHypP` from scalar data: the spectral
  window `[λ, Λ]` of the lift covariance, the regularization `v`, the threshold bound `h`,
  the column sizes (`Σᵢ Aⱼᵢ² = 1`, `Aⱼᵢ² ≤ M₁`, `Σᵢ Aⱼᵢ⁴ ≤ m₄`, `|Rⱼᵢ| ≤ (σ/2)Aⱼᵢ²`), the Gram
  lower bound `g_A` and the smallness conditions on `K_b`.
-/
import SelfNormalized.Section814LiftSize

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open SelfNormalized.GaussianOrthant

variable {k : ℕ}

/-- The regularized lift covariance `C + v I`. -/
def regCov (C : Fin k → Fin k → ℝ) (v : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun j l => C j l + if j = l then v else 0

theorem bil_regCov (C : Fin k → Fin k → ℝ) (v : ℝ) (a : Fin k → ℝ) :
    bil (regCov C v) a a = qf C a + v * ∑ j, a j ^ 2 := by
  unfold bil qf regCov
  have e : ∀ i, ∑ j, a i * ((C i j + if i = j then v else 0) * a j) =
      ∑ j, a i * a j * C i j + v * a i ^ 2 := fun i => by
    have h2 : ∑ j, a i * ((if i = j then v else 0) * a j) = v * a i ^ 2 := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp; ring
    rw [← h2, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp only [e, sum_add_distrib, mul_sum]

theorem regCov_symm {C : Fin k → Fin k → ℝ} (hC : ∀ j l, C j l = C l j) (v : ℝ) (j l : Fin k) :
    regCov C v j l = regCov C v l j := by
  unfold regCov; rw [hC j l]; congr 1; by_cases h : j = l <;> simp [h, eq_comm]

/-- **The per-intersection lift hypotheses from scalar data.** -/
def LiftRowsHypP.ofData (ν : ProbabilityMeasure ℝ) {B : ℝ} (hB : 0 ≤ B) {d : ℕ} {θ T c u₁ : ℝ}
    {n : ℕ} (A R : Fin k → Vec n) (t : Vec k) (hd : 1 ≤ d) (hθ : 1 ≤ θ) (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (v : ℝ≥0) (hv : v ≠ 0) {lam Λ : ℝ} (hlam : 0 < lam)
    (hqlo : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x)
    (hqhi : ∀ x, qf (liftCov ν A R) x ≤ Λ * ∑ j, x j ^ 2)
    (h : ℝ) (ht : ∀ i, |t i| ≤ h) (δs : ℝ) (hδs : 0 < δs)
    {σ M₁ m₄ : ℝ} (hσ : 0 ≤ σ) (hk : 0 < k) (hM₁ : 0 < M₁) (hR : ∀ j i, |R j i| ≤ σ / 2 * A j i ^ 2)
    (hA1 : ∀ j, ∑ i, A j i ^ 2 = 1) (hM : ∀ j i, A j i ^ 2 ≤ M₁) (hm₄ : 0 < m₄)
    (h4 : ∀ j, ∑ i, A j i ^ 4 ≤ m₄) (gA : ℝ)
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2)
    (hcg : 0 < c * (2 * π ^ 2 * gA)) (r : ℝ) (hr0 : 0 ≤ r)
    (hT : Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) *
      Real.sqrt (k * M₁) ≤ T)
    (hsB : Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) *
      Real.sqrt (k * M₁) * B ≤ 1)
    (hKb : (Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
      (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1)) * Real.sqrt (k * M₁) ≤ 1 / 4)
    (hsm : ((Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
        (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1))) ^ 3 * Real.sqrt ((k : ℝ) ^ 3 * m₄) / 6 +
      ((Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
        (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1))) ^ 4 * ((k : ℝ) ^ 2 * m₄) ≤ 1) :
    LiftRowsHypP ν B d θ T c u₁ A R t :=
  have hsym : ∀ j l, regCov (liftCov ν A R) v j l = regCov (liftCov ν A R) v l j :=
    regCov_symm (liftCov_symm A R) v
  have hlv : 0 < lam + v := by have := NNReal.coe_nonneg v; linarith
  have hΛv : 0 < Λ + v := by
    have h1 := hqlo (fun _ => 1); have h2 := hqhi (fun _ => 1)
    have hk' : (0 : ℝ) < ∑ _j : Fin k, (1 : ℝ) ^ 2 := by simp [hk]
    have : lam ≤ Λ := le_of_mul_le_mul_right (h1.trans h2) hk'
    have := NNReal.coe_nonneg v; linarith
  have hlo' : ∀ z, (lam + v) * (∑ i, (z i) ^ 2) ≤ bil (regCov (liftCov ν A R) v) z z := fun z => by
    rw [bil_regCov]; have := hqlo z; linarith
  have hhi' : ∀ z, bil (regCov (liftCov ν A R) v) z z ≤ (Λ + v) * (∑ i, (z i) ^ 2) := fun z => by
    rw [bil_regCov]; have := hqhi z; linarith
  have P := covariance_precision_bounds (regCov (liftCov ν A R) v) hsym hlv hΛv hlo' hhi'
  have sizes := lift_sizes A R (S := Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))))
    (m3 := ∫ w, w ^ 3 ∂(ν : Measure ℝ)) hσ hM₁.le (Real.sqrt_nonneg _) hr0 hB hR hA1 hM h4
  { hd := hd, hθ := hθ, hc := hc, hdamp := hdamp, v := v, hv := hv,
    Rm := regCov (liftCov ν A R) v, H := (regCov (liftCov ν A R) v)⁻¹,
    rs := hsym, hs := P.2.1, hinv := P.1,
    cH := (Λ + v)⁻¹, BH := (lam + v)⁻¹, KR := Λ + v, κR := lam + v,
    hcH := inv_pos.mpr hΛv, hBH := (inv_pos.mpr hlv).le, hKR := hΛv.le, hκR := hlv,
    hlo := P.2.2.1, hhi := P.2.2.2, hr := hhi', hrlo := hlo',
    h := h, ht := ht, hRQ := bil_regCov _ _,
    hC := fun j => by
      have := hqlo (Pi.single j 1)
      rw [qf_single] at this
      have e : ∑ i, (Pi.single j (1 : ℝ) : Fin k → ℝ) i ^ 2 = 1 := by
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp
      rw [e, mul_one] at this; linarith,
    δs := δs, hδs := hδs,
    ρA := Real.sqrt (k * M₁), ρR := σ / 2 * (k * M₁), gA := gA, lam := lam, r := r,
    ρAi := rowNA A, ρRi := rowNA R,
    hρA := Real.sqrt_pos.mpr (by positivity), hρR := by positivity,
    hρAi := rowNA_nonneg A, hρRi := rowNA_nonneg R,
    hA := fun i => by rw [Real.sq_sqrt (by positivity), ← rowNA_sq]; exact rowNA_sq_le A hM i,
    hR := fun i => by
      rw [← rowNA_sq]
      apply pow_le_pow_left₀ (rowNA_nonneg R i)
      exact (rowNR_le A R hσ hR i).trans
        (mul_le_mul_of_nonneg_left (rowNA_sq_le A hM i) (by positivity)),
    hAi := fun i => (rowNA_sq A i).symm.le, hRi := fun i => (rowNA_sq R i).symm.le,
    hgA := hgA, hcg := hcg, hlam := hlam, hqf := hqlo, hr0 := hr0,
    Q4 := (k : ℝ) ^ 2 * m₄, hQ4 := by positivity,
    hA4 := by
      have := sum_rowNA_four A h4
      simp_rw [← rowNA_sq]
      refine le_trans (le_of_eq ?_) this
      exact sum_congr rfl fun i _ => by ring,
    hT := by simpa using hT,
    hsB := by simpa using hsB,
    hb := fun i => le_trans (by simpa using sizes.2.1 i) hKb,
    hsmall := by
      have h3 := sizes.2.2.1
      have h4' := sizes.2.2.2.1
      simp only [inv_inv] at h3 h4' ⊢
      linarith }

theorem LiftRowsHypP.ofData_relX_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (hB : 0 ≤ B) {d : ℕ} {θ T c u₁ : ℝ}
    {n : ℕ} (A R : Fin k → Vec n) (t : Vec k) (hd : 1 ≤ d) (hθ : 1 ≤ θ) (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (v : ℝ≥0) (hv : v ≠ 0) {lam Λ : ℝ} (hlam : 0 < lam)
    (hqlo : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x)
    (hqhi : ∀ x, qf (liftCov ν A R) x ≤ Λ * ∑ j, x j ^ 2)
    (h : ℝ) (ht : ∀ i, |t i| ≤ h) (δs : ℝ) (hδs : 0 < δs)
    {σ M₁ m₄ : ℝ} (hσ : 0 ≤ σ) (hk : 0 < k) (hM₁ : 0 < M₁) (hR : ∀ j i, |R j i| ≤ σ / 2 * A j i ^ 2)
    (hA1 : ∀ j, ∑ i, A j i ^ 2 = 1) (hM : ∀ j i, A j i ^ 2 ≤ M₁) (hm₄ : 0 < m₄)
    (h4 : ∀ j, ∑ i, A j i ^ 4 ≤ m₄) (gA : ℝ)
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2)
    (hcg : 0 < c * (2 * π ^ 2 * gA)) (r : ℝ) (hr0 : 0 ≤ r)
    (hT : Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) *
      Real.sqrt (k * M₁) ≤ T)
    (hsB : Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) *
      Real.sqrt (k * M₁) * B ≤ 1)
    (hKb : (Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
      (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1)) * Real.sqrt (k * M₁) ≤ 1 / 4)
    (hsm : ((Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
        (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1))) ^ 3 * Real.sqrt ((k : ℝ) ^ 3 * m₄) / 6 +
      ((Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
        (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1))) ^ 4 * ((k : ℝ) ^ 2 * m₄) ≤ 1) :
    let S := Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ)))
    let Kb := (S + 2 * π * r) * (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1))
    let s₃ := Kb ^ 3 * Real.sqrt ((k : ℝ) ^ 3 * m₄)
    let s₄ := Kb ^ 4 * ((k : ℝ) ^ 2 * m₄)
    let τ₁ := (S ^ 2 * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| * (σ / 2) + 2 / 9 * S ^ 3 * B ^ 3) *
      Real.sqrt ((k : ℝ) ^ 3 * m₄)
    let τ₂ := S * (σ / 2) * (B ^ 2 + 1) * k * Real.exp (S * (σ / 2) * (B ^ 2 + 1) * (k * M₁))
    let β₀ := S * Real.sqrt (k * M₁) * B + S * (σ / 2 * (k * M₁)) * (B ^ 2 + 1)
    let β₁ := 2 * π * (Real.sqrt (k * M₁) * B + σ / 2 * (k * M₁) * (B ^ 2 + 1))
    (LiftRowsHypP.ofData ν hB A R t hd hθ hc hdamp v hv hlam hqlo hqhi h ht δs hδs hσ hk hM₁ hR hA1 hM hm₄ h4 gA hgA hcg r hr0 hT hsB hKb hsm).relX ≤
      (2 * s₄ * Real.exp (s₃ / 6 + 2 * s₄) + Real.exp (θ * s₃ / 6) / θ ^ (d + 1)) *
          (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) +
        (Real.exp τ₁ * Real.exp (τ₂ * Real.exp (c * u₁ ^ 2))) *
          (Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 2)) * (π / (c * (2 * π ^ 2 * gA) / 2)) ^ ((k : ℝ) / 2) +
            Real.exp (-(c * (u₁ ^ 2 * gA ^ 2 / (4 * ((k : ℝ) ^ 2 * m₄))))) *
              (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) +
        (Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d) *
          (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2)) := by
  intro S Kb s₃ s₄ τ₁ τ₂ β₀ β₁
  have sizes := lift_sizes A R (S := S) (m3 := ∫ w, w ^ 3 ∂(ν : Measure ℝ)) hσ hM₁.le
    (Real.sqrt_nonneg _) hr0 hB hR hA1 hM h4
  obtain ⟨hb0, hbK, h3, h4', hτ1, hτ2⟩ := sizes
  have hb : ∀ i, (S + 2 * π * r) * (rowNA A i * B + rowNA R i * (B ^ 2 + 1)) ≤ 1 / 4 :=
    fun i => (hbK i).trans hKb
  exact bandErrorUP_le ν d hθ B c u₁ hc v S r (2 * π ^ 2 * gA) lam
    (u₁ ^ 2 * gA ^ 2 / (4 * ((k : ℝ) ^ 2 * m₄))) β₀ β₁ hcg hlam (rowNA A) (rowNA R)
    (fun i => (S + 2 * π * r) * (rowNA A i * B + rowNA R i * (B ^ 2 + 1))) hb0 hb h3 h4' hτ1 hτ2

theorem LiftRowsHypP.ofData_relK (ν : ProbabilityMeasure ℝ) {B : ℝ} (hB : 0 ≤ B) {d : ℕ} {θ T c u₁ : ℝ}
    {n : ℕ} (A R : Fin k → Vec n) (t : Vec k) (hd : 1 ≤ d) (hθ : 1 ≤ θ) (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (v : ℝ≥0) (hv : v ≠ 0) {lam Λ : ℝ} (hlam : 0 < lam)
    (hqlo : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x)
    (hqhi : ∀ x, qf (liftCov ν A R) x ≤ Λ * ∑ j, x j ^ 2)
    (h : ℝ) (ht : ∀ i, |t i| ≤ h) (δs : ℝ) (hδs : 0 < δs)
    {σ M₁ m₄ : ℝ} (hσ : 0 ≤ σ) (hk : 0 < k) (hM₁ : 0 < M₁) (hR : ∀ j i, |R j i| ≤ σ / 2 * A j i ^ 2)
    (hA1 : ∀ j, ∑ i, A j i ^ 2 = 1) (hM : ∀ j i, A j i ^ 2 ≤ M₁) (hm₄ : 0 < m₄)
    (h4 : ∀ j, ∑ i, A j i ^ 4 ≤ m₄) (gA : ℝ)
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2)
    (hcg : 0 < c * (2 * π ^ 2 * gA)) (r : ℝ) (hr0 : 0 ≤ r)
    (hT : Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) *
      Real.sqrt (k * M₁) ≤ T)
    (hsB : Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) *
      Real.sqrt (k * M₁) * B ≤ 1)
    (hKb : (Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
      (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1)) * Real.sqrt (k * M₁) ≤ 1 / 4)
    (hsm : ((Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
        (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1))) ^ 3 * Real.sqrt ((k : ℝ) ^ 3 * m₄) / 6 +
      ((Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
        (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1))) ^ 4 * ((k : ℝ) ^ 2 * m₄) ≤ 1) :
    (LiftRowsHypP.ofData ν hB A R t hd hθ hc hdamp v hv hlam hqlo hqhi h ht δs hδs hσ hk hM₁ hR hA1 hM hm₄ h4 gA hgA hcg r hr0 hT hsB hKb hsm).relK =
      2 * Real.exp ((Λ + v) / 2) * Real.exp (1 + (lam + v)⁻¹ / 2) * Real.sqrt (π / ((Λ + v)⁻¹ / 2)) :=
  rfl

theorem LiftRowsHypP.ofData_absP_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (hB : 0 ≤ B) {d : ℕ} {θ T c u₁ : ℝ}
    {n : ℕ} (A R : Fin k → Vec n) (t : Vec k) (hd : 1 ≤ d) (hθ : 1 ≤ θ) (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (v : ℝ≥0) (hv : v ≠ 0) {lam Λ : ℝ} (hlam : 0 < lam)
    (hqlo : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x)
    (hqhi : ∀ x, qf (liftCov ν A R) x ≤ Λ * ∑ j, x j ^ 2)
    (h : ℝ) (ht : ∀ i, |t i| ≤ h) (δs : ℝ) (hδs : 0 < δs)
    {σ M₁ m₄ : ℝ} (hσ : 0 ≤ σ) (hk : 0 < k) (hM₁ : 0 < M₁) (hR : ∀ j i, |R j i| ≤ σ / 2 * A j i ^ 2)
    (hA1 : ∀ j, ∑ i, A j i ^ 2 = 1) (hM : ∀ j i, A j i ^ 2 ≤ M₁) (hm₄ : 0 < m₄)
    (h4 : ∀ j, ∑ i, A j i ^ 4 ≤ m₄) (gA : ℝ)
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2)
    (hcg : 0 < c * (2 * π ^ 2 * gA)) (r : ℝ) (hr0 : 0 ≤ r)
    (hT : Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) *
      Real.sqrt (k * M₁) ≤ T)
    (hsB : Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) *
      Real.sqrt (k * M₁) * B ≤ 1)
    (hKb : (Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
      (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1)) * Real.sqrt (k * M₁) ≤ 1 / 4)
    (hsm : ((Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
        (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1))) ^ 3 * Real.sqrt ((k : ℝ) ^ 3 * m₄) / 6 +
      ((Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
        (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1))) ^ 4 * ((k : ℝ) ^ 2 * m₄) ≤ 1)
    (weights : weightClass ν B) (hc' : 0 < c) {M2 : ℝ}
    (hM2 : ∫ x, edgeρd ν d x ^ 2
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤ M2) :
    (LiftRowsHypP.ofData ν hB A R t hd hθ hc hdamp v hv hlam hqlo hqhi h ht δs hδs hσ hk hM₁ hR hA1 hM hm₄ h4 gA hgA hcg r hr0 hT hsB hKb hsm).absP ≤
      (Real.sqrt (k * (Real.exp (1 / 2) * (δs / Real.sqrt c +
        Real.exp (-(c * (u₁ ^ 2 / (4 * m₄))))))) + k * (v / δs ^ 2)) +
      Real.sqrt M2 * (Real.sqrt (k * (2 * δs / Real.sqrt (2 * π * lam))) + k * (v / δs ^ 2)) :=
  (LiftRowsHypP.ofData ν hB A R t hd hθ hc hdamp v hv hlam hqlo hqhi h ht δs hδs hσ hk hM₁ hR hA1 hM hm₄ h4 gA hgA hcg r hr0 hT hsB hKb hsm).absP_le weights hc' hA1 hm₄ h4 hM2

/-- Cauchy–Schwarz for the `R`-part of the lift covariance. -/
theorem sum_xR_sq_le {n : ℕ} (A R : Fin k → Vec n) {σ m₄ : ℝ} (hσ : 0 ≤ σ)
    (hR : ∀ j i, |R j i| ≤ σ / 2 * A j i ^ 2) (h4 : ∀ j, ∑ i, A j i ^ 4 ≤ m₄) (x : Fin k → ℝ) :
    ∑ i, (∑ j, x j * R j i) ^ 2 ≤ (σ / 2) ^ 2 * ((k : ℝ) ^ 2 * m₄) * ∑ j, x j ^ 2 := by
  have hm₄ : 0 ≤ (k : ℝ) ^ 2 * m₄ := le_trans (sum_nonneg fun i _ => by positivity) (sum_rowNA_four A h4)
  calc ∑ i, (∑ j, x j * R j i) ^ 2 ≤ ∑ i, (∑ j, x j ^ 2) * rowNA R i ^ 2 := sum_le_sum fun i _ => by
        rw [rowNA_sq]; exact sum_mul_sq_le_sq_mul_sq univ x (fun j => R j i)
    _ ≤ ∑ i, (∑ j, x j ^ 2) * ((σ / 2) ^ 2 * rowNA A i ^ 4) := sum_le_sum fun i _ => by
        apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun j _ => sq_nonneg _)
        have := pow_le_pow_left₀ (rowNA_nonneg R i) (rowNR_le A R hσ hR i) 2
        nlinarith
    _ = (σ / 2) ^ 2 * (∑ i, rowNA A i ^ 4) * ∑ j, x j ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun j _ => sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (sum_rowNA_four A h4) (by positivity)

/-- **Spectral window of the lift covariance** from the Gram window of `A` and small `R`. -/
theorem liftCov_window (ν : ProbabilityMeasure ℝ) {n : ℕ} (A R : Fin k → Vec n) {σ m₄ gA ΓA : ℝ}
    (hσ : 0 ≤ σ) (hR : ∀ j i, |R j i| ≤ σ / 2 * A j i ^ 2) (h4 : ∀ j, ∑ i, A j i ^ 4 ≤ m₄)
    (hκ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2)
    (hΓA : ∀ x : Fin k → ℝ, ∑ i, (∑ j, x j * A j i) ^ 2 ≤ ΓA * ∑ j, x j ^ 2) (x : Fin k → ℝ) :
    (gA / 2 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 * ((σ / 2) ^ 2 * ((k : ℝ) ^ 2 * m₄))) * ∑ j, x j ^ 2 ≤
        qf (liftCov ν A R) x ∧
      qf (liftCov ν A R) x ≤ (2 * ΓA + ((∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 +
        |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1|) * ((σ / 2) ^ 2 * ((k : ℝ) ^ 2 * m₄))) * ∑ j, x j ^ 2 := by
  set m3 := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  set m4 := ∫ w, w ^ 4 ∂(ν : Measure ℝ)
  have hRb := sum_xR_sq_le A R hσ hR h4 x
  set Q := (σ / 2) ^ 2 * ((k : ℝ) ^ 2 * m₄)
  rw [qf_liftCov]
  set a : Fin n → ℝ := fun i => ∑ j, x j * A j i
  set b : Fin n → ℝ := fun i => ∑ j, x j * R j i
  have hsa := hgA x
  have hsa' := hΓA x
  have hX : 0 ≤ ∑ j, x j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  constructor
  · have pt : ∀ i, a i ^ 2 / 2 - m3 ^ 2 * b i ^ 2 ≤
        a i ^ 2 + 2 * a i * b i * m3 + b i ^ 2 * (m4 - 1) := fun i => by
      have hk' : b i ^ 2 * m3 ^ 2 ≤ b i ^ 2 * (m4 - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      nlinarith [sq_nonneg (a i / 2 + m3 * b i)]
    have hs := sum_le_sum fun i (_ : i ∈ univ) => pt i
    have e : ∑ i, (a i ^ 2 / 2 - m3 ^ 2 * b i ^ 2) = (∑ i, a i ^ 2) / 2 - m3 ^ 2 * ∑ i, b i ^ 2 := by
      rw [sum_sub_distrib, sum_div, mul_sum]
    rw [e] at hs
    have : m3 ^ 2 * ∑ i, b i ^ 2 ≤ m3 ^ 2 * (Q * ∑ j, x j ^ 2) :=
      mul_le_mul_of_nonneg_left hRb (sq_nonneg _)
    nlinarith
  · have pt : ∀ i, a i ^ 2 + 2 * a i * b i * m3 + b i ^ 2 * (m4 - 1) ≤
        2 * a i ^ 2 + (m3 ^ 2 + |m4 - 1|) * b i ^ 2 := fun i => by
      have h1 : b i ^ 2 * (m4 - 1) ≤ |m4 - 1| * b i ^ 2 := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      nlinarith [sq_nonneg (a i - m3 * b i)]
    have hs := sum_le_sum fun i (_ : i ∈ univ) => pt i
    have e : ∑ i, (2 * a i ^ 2 + (m3 ^ 2 + |m4 - 1|) * b i ^ 2) =
        2 * ∑ i, a i ^ 2 + (m3 ^ 2 + |m4 - 1|) * ∑ i, b i ^ 2 := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    rw [e] at hs
    have : (m3 ^ 2 + |m4 - 1|) * ∑ i, b i ^ 2 ≤ (m3 ^ 2 + |m4 - 1|) * (Q * ∑ j, x j ^ 2) :=
      mul_le_mul_of_nonneg_left hRb (by positivity)
    nlinarith

/-! ### The lift columns of an intersection -/

section LiftColumns

variable {n p : ℕ} (y : Rows n p) (s : ℝ)

theorem liftA_eq_colA {k : ℕ} (e : Fin k → Fin p) (j : Fin k) (i : Fin n) :
    liftA y e j i = colA y (e j) i := rfl

theorem liftR_abs_le {k : ℕ} (e : Fin k → Fin p) (j : Fin k) (i : Fin n) :
    |liftR y e s j i| ≤ |s| / 2 * liftA y e j i ^ 2 := by
  unfold liftR liftA
  rw [div_pow, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
  rcases eq_or_lt_of_le (sum_nonneg fun i _ => sq_nonneg (dev y i (e j)) :
      (0 : ℝ) ≤ ∑ i, dev y i (e j) ^ 2) with hD | hD
  · rw [← hD]; simp
  · have e1 : -s * dev y i (e j) ^ 2 / (2 * ∑ i, dev y i (e j) ^ 2) =
        -(s / 2 * (dev y i (e j) ^ 2 / ∑ i, dev y i (e j) ^ 2)) := by field_simp
    rw [e1, abs_neg, abs_mul, abs_div s 2, abs_two, abs_div, abs_of_nonneg (sq_nonneg (dev y i (e j))),
      abs_of_pos hD]

theorem liftA_sq_sum {k : ℕ} (e : Fin k → Fin p) (hD : ∀ j, 0 < ∑ i, dev y i (e j) ^ 2) (j : Fin k) :
    ∑ i, liftA y e j i ^ 2 = 1 := colA_sq_sum y (e j) (hD j)

end LiftColumns

theorem posDef_of_bil {M : Matrix (Fin k) (Fin k) ℝ} (rs : ∀ i j, M i j = M j i) {κ : ℝ}
    (hκ : 0 < κ) (hlo : ∀ z, κ * (∑ i, (z i) ^ 2) ≤ bil M z z) : M.PosDef := by
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, rs j i]
  · have e : dotProduct (star x) (M.mulVec x) = bil M x x := by
      simp [bil, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [e]
    have hpos : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact lt_of_lt_of_le (by simp at hi; positivity : 0 < x i ^ 2)
        (single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
    exact lt_of_lt_of_le (mul_pos hκ hpos) (hlo x)

theorem enumJ_inj {p : ℕ} (J : Finset (Fin p)) : Function.Injective (enumJ J) :=
  (J.orderEmbOfFin rfl).injective

end Section811
end OrdinaryWildThreeHalves
