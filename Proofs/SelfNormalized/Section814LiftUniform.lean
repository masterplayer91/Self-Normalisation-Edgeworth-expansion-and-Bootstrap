/-
  The `hJ` input of `exactRest_le` for the actual lift columns of the data: for every retained
  intersection `J` (`|J| ≤ k+1`) the lift error is at most `E·(C^{|J|}·P(∀j∈J, s ≤ (A''g)_j)) + a`,
  from column data (`Dⱼ > 0`, `colA² ≤ M₁`, `Σ colA⁴ ≤ m₄`), a **sparse Gram window**
  `[g_A, Γ_A]` over intersections of size `≤ k+1`, a global factor `A''` of `liftCovG + vI`, and
  scalar inequalities (`relXBound`, `absBound`, `relKBound`, `smallOK`) in `|J|`.
-/
import SelfNormalized.Section814LiftBuild

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open SelfNormalized.GaussianOrthant

/-- The tilt radius scale `S` at size `K`. -/
def liftScale (lam v h : ℝ) (K : ℕ) : ℝ :=
  Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((K : ℝ) * h ^ 2) + (K : ℝ)))

/-- The smallness conditions of `LiftRowsHypP.ofData` at size `K`. -/
def smallOK (B T lam v h σ M₁ m₄ r : ℝ) (K : ℕ) : Prop :=
  liftScale lam v h K * Real.sqrt (K * M₁) ≤ T ∧
  liftScale lam v h K * Real.sqrt (K * M₁) * B ≤ 1 ∧
  (liftScale lam v h K + 2 * π * r) * (B + σ / 2 * Real.sqrt (K * M₁) * (B ^ 2 + 1)) *
    Real.sqrt (K * M₁) ≤ 1 / 4 ∧
  ((liftScale lam v h K + 2 * π * r) * (B + σ / 2 * Real.sqrt (K * M₁) * (B ^ 2 + 1))) ^ 3 *
      Real.sqrt ((K : ℝ) ^ 3 * m₄) / 6 +
    ((liftScale lam v h K + 2 * π * r) * (B + σ / 2 * Real.sqrt (K * M₁) * (B ^ 2 + 1))) ^ 4 *
      ((K : ℝ) ^ 2 * m₄) ≤ 1

/-- The explicit band-error bound at size `K`. -/
def relXBound (ν : ProbabilityMeasure ℝ) (d : ℕ) (θ B c u₁ : ℝ) (n : ℕ) (v lam gA r σ M₁ m₄ h : ℝ)
    (K : ℕ) : ℝ :=
  let S := liftScale lam v h K
  let Kb := (S + 2 * π * r) * (B + σ / 2 * Real.sqrt (K * M₁) * (B ^ 2 + 1))
  let s₃ := Kb ^ 3 * Real.sqrt ((K : ℝ) ^ 3 * m₄)
  let s₄ := Kb ^ 4 * ((K : ℝ) ^ 2 * m₄)
  let τ₁ := (S ^ 2 * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| * (σ / 2) + 2 / 9 * S ^ 3 * B ^ 3) *
    Real.sqrt ((K : ℝ) ^ 3 * m₄)
  let τ₂ := S * (σ / 2) * (B ^ 2 + 1) * K * Real.exp (S * (σ / 2) * (B ^ 2 + 1) * (K * M₁))
  let β₀ := S * Real.sqrt (K * M₁) * B + S * (σ / 2 * (K * M₁)) * (B ^ 2 + 1)
  let β₁ := 2 * π * (Real.sqrt (K * M₁) * B + σ / 2 * (K * M₁) * (B ^ 2 + 1))
  (2 * s₄ * Real.exp (s₃ / 6 + 2 * s₄) + Real.exp (θ * s₃ / 6) / θ ^ (d + 1)) *
      (π / (2 * π ^ 2 * lam)) ^ ((K : ℝ) / 2) +
    (Real.exp τ₁ * Real.exp (τ₂ * Real.exp (c * u₁ ^ 2))) *
      (Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 2)) * (π / (c * (2 * π ^ 2 * gA) / 2)) ^ ((K : ℝ) / 2) +
        Real.exp (-(c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄))))) *
          (π / (2 * π ^ 2 * v)) ^ ((K : ℝ) / 2)) +
    (Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d) *
      (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((K : ℝ) / 2))

/-- The comparison constant at size `K`. -/
def relKBound (lam Λ v : ℝ) : ℝ :=
  2 * Real.exp ((Λ + v) / 2) * Real.exp (1 + (lam + v)⁻¹ / 2) * Real.sqrt (π / ((Λ + v)⁻¹ / 2))

/-- The absolute smoothing bound at size `K`. -/
def absBound (c u₁ m₄ δs v lam M2 : ℝ) (K : ℕ) : ℝ :=
  (Real.sqrt (K * (Real.exp (1 / 2) * (δs / Real.sqrt c +
      Real.exp (-(c * (u₁ ^ 2 / (4 * m₄))))))) + K * (v / δs ^ 2)) +
    Real.sqrt M2 * (Real.sqrt (K * (2 * δs / Real.sqrt (2 * π * lam))) + K * (v / δs ^ 2))

/-- **The `hJ` input for the data's lift columns.** -/
theorem hJ_of_data {p : ℕ} {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) {d : ℕ} {θ T c u₁ : ℝ} {n : ℕ} (y : Rows n p) (s : ℝ) (S : Finset (Fin p))
    (k : ℕ) (hd : 1 ≤ d) (hθ : 1 ≤ θ) (hc : 0 < c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (v : ℝ≥0) (hv : v ≠ 0) (A'' : Matrix (Fin p) (Fin p) ℝ)
    (hfac : ∀ a b, ∑ m, A'' a m * A'' b m = liftCovG ν y s a b + if a = b then (v : ℝ) else 0)
    (hκ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hD : ∀ j ∈ S, 0 < ∑ i, dev y i j ^ 2) {M₁ m₄ : ℝ} (hM₁ : 0 < M₁) (hm₄ : 0 < m₄)
    (hM : ∀ j ∈ S, ∀ i, colA y j i ^ 2 ≤ M₁) (h4 : ∀ j ∈ S, ∑ i, colA y j i ^ 4 ≤ m₄)
    {gA ΓA : ℝ} (hcg : 0 < c * (2 * π ^ 2 * gA))
    (hgram : ∀ J, J ⊆ S → J.card ≤ k + 1 → ∀ x : Fin J.card → ℝ,
      gA * ∑ l, x l ^ 2 ≤ ∑ i, (∑ l, x l * colA y (enumJ J l) i) ^ 2 ∧
      ∑ i, (∑ l, x l * colA y (enumJ J l) i) ^ 2 ≤ ΓA * ∑ l, x l ^ 2)
    (lam Λ r : ℕ → ℝ)
    (hlamK : ∀ K : ℕ, lam K = gA / 2 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 *
      ((|s| / 2) ^ 2 * ((K : ℝ) ^ 2 * m₄)))
    (hΛK : ∀ K : ℕ, Λ K = 2 * ΓA + ((∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 +
      |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1|) * ((|s| / 2) ^ 2 * ((K : ℝ) ^ 2 * m₄)))
    (hlam : ∀ K, 1 ≤ K → K ≤ k + 1 → 0 < lam K) (hr0 : ∀ K, 0 ≤ r K)
    (δs : ℝ) (hδs : 0 < δs)
    (hsmall : ∀ K, 1 ≤ K → K ≤ k + 1 → smallOK B T (lam K) v |s| |s| M₁ m₄ (r K) K)
    {M2 E C₁ C₂ a : ℝ} (hE0 : 0 ≤ E) (hC₁ : 0 ≤ C₁)
    (hM2 : ∫ x, edgeρd ν d x ^ 2
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤ M2)
    (hX : ∀ K, 1 ≤ K → K ≤ k + 1 →
      relXBound ν d θ B c u₁ n v (lam K) gA (r K) |s| M₁ m₄ |s| K ≤ E * C₁ ^ K)
    (hK : ∀ K, 1 ≤ K → K ≤ k + 1 → relKBound (lam K) (Λ K) v ≤ C₂)
    (ha : ∀ K, 1 ≤ K → K ≤ k + 1 → absBound c u₁ m₄ δs v (lam K) M2 K ≤ a)
    (hempty : |(sample ν n).real (liftVec (liftA y (enumJ ∅)) (liftR y (enumJ ∅) s) ⁻¹'
        orthant (fun _ => s)) - edgeWd ν d y s ∅| ≤ a) :
    ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤
        E * ((C₁ * C₂) ^ J.card * (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}) + a := by
  intro J hJS hJk
  rcases Nat.eq_zero_or_pos J.card with h0 | hpos
  · have hJ0 : J = ∅ := Finset.card_eq_zero.mp h0
    subst hJ0
    refine hempty.trans ?_
    have : 0 ≤ E * ((C₁ * C₂) ^ (∅ : Finset (Fin p)).card *
        (stdPi (Fin p)).real {g | ∀ j ∈ (∅ : Finset (Fin p)), s ≤ subObs A'' id g j}) := by
      simp only [Finset.card_empty, pow_zero, one_mul]
      exact mul_nonneg hE0 measureReal_nonneg
    linarith
  set K := J.card with hKdef
  have hK1 : 1 ≤ K := hpos
  set e := enumJ J
  have heS : ∀ l, e l ∈ S := fun l => hJS (Finset.orderEmbOfFin_mem J rfl l)
  set A := liftA y e
  set R := liftR y e s
  have hA1 : ∀ j, ∑ i, A j i ^ 2 = 1 := liftA_sq_sum y e (fun j => hD _ (heS j))
  have hR : ∀ j i, |R j i| ≤ |s| / 2 * A j i ^ 2 := fun j i => liftR_abs_le y s e j i
  have hMA : ∀ j i, A j i ^ 2 ≤ M₁ := fun j i => hM _ (heS j) i
  have h4A : ∀ j, ∑ i, A j i ^ 4 ≤ m₄ := fun j => h4 _ (heS j)
  have hgA : ∀ x : Fin K → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2 :=
    fun x => (hgram J hJS hJk x).1
  have hΓA : ∀ x : Fin K → ℝ, ∑ i, (∑ j, x j * A j i) ^ 2 ≤ ΓA * ∑ j, x j ^ 2 :=
    fun x => (hgram J hJS hJk x).2
  have win := liftCov_window ν A R (abs_nonneg s) hR h4A hκ hgA hΓA
  have hqlo : ∀ x, lam K * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x := fun x => by
    rw [hlamK K]; simpa [Fintype.card_fin] using (win x).1
  have hqhi : ∀ x, qf (liftCov ν A R) x ≤ Λ K * ∑ j, x j ^ 2 := fun x => by
    rw [hΛK K]; simpa [Fintype.card_fin] using (win x).2
  obtain ⟨hT, hsB, hKb, hsm⟩ := hsmall K hK1 hJk
  have ht : ∀ i : Fin K, |(fun _ => s : Fin K → ℝ) i| ≤ |s| := fun _ => le_rfl
  let L := LiftRowsHypP.ofData ν hB A R (fun _ => s) hd hθ hc.le hdamp v hv (hlam K hK1 hJk) hqlo hqhi
    |s| ht δs hδs (abs_nonneg s) hpos hM₁ hR hA1 hMA hm₄ h4A gA hgA hcg (r K) (hr0 K) hT hsB hKb hsm
  have hRm : ∀ j l, L.Rm j l = ∑ m, A'' (e j) m * A'' (e l) m := fun j l => by
    show regCov (liftCov ν A R) v j l = _
    rw [hfac, regCov, liftCov_enum]
    congr 1
    by_cases hjl : j = l
    · subst hjl; simp
    · have : e j ≠ e l := fun h => hjl (enumJ_inj J h)
      simp [hjl, this]
  have pd : L.Rm.PosDef := posDef_of_bil L.rs L.hκR L.hrlo
  have hX' := LiftRowsHypP.ofData_relX_le ν hB A R (fun _ => s) hd hθ hc.le hdamp v hv
    (hlam K hK1 hJk) hqlo hqhi |s| ht δs hδs (abs_nonneg s) hpos hM₁ hR hA1 hMA hm₄ h4A gA hgA hcg
    (r K) (hr0 K) hT hsB hKb hsm
  have hrelX : L.relX ≤ E * C₁ ^ K := le_trans hX' (hX K hK1 hJk)
  have hrelK : L.relK ≤ C₂ := by
    rw [LiftRowsHypP.ofData_relK]; exact hK K hK1 hJk
  have habs : L.absP ≤ a := le_trans
    (LiftRowsHypP.ofData_absP_le ν hB A R (fun _ => s) hd hθ hc.le hdamp v hv (hlam K hK1 hJk) hqlo
      hqhi |s| ht δs hδs (abs_nonneg s) hpos hM₁ hR hA1 hMA hm₄ h4A gA hgA hcg (r K) (hr0 K) hT hsB
      hKb hsm weights hc hM2) (ha K hK1 hJk)
  have hEC : 0 ≤ E * C₁ ^ K := mul_nonneg hE0 (pow_nonneg hC₁ _)
  have main := lift_rel_J weights hB y s J L A'' hRm pd hEC hrelX hrelK habs
  calc _ ≤ _ := main
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 1000000 in
/-- **Reduction of the band-error bound to four scalar conditions.** With `θ s₃ ≤ 6`,
`s₄ ≤ Q ≤ 1`, the tilt exponents absorbed by half the Gaussian decay in `r`, and three
`ε`-conditions (Gaussian tail in `r`, plateau floor, order-`d` tail), the bound is
`(2e³Q + e/θ^{d+1})·κ₁ + ε(κ₂ + 1 + κ₄)` with the dimension factors `κᵢ = (·)^{K/2}`. -/
theorem relXBound_le (ν : ProbabilityMeasure ℝ) (d : ℕ) {θ : ℝ} (hθ : 1 ≤ θ) (B c u₁ : ℝ)
    (n : ℕ) (v : ℝ≥0) (lam gA r σ M₁ m₄ h : ℝ) (K : ℕ) (hc : 0 ≤ c) (hlam : 0 < lam)
    (hcg : 0 < c * (2 * π ^ 2 * gA)) (hm₄ : 0 ≤ m₄) {Q ε : ℝ} (hQ1 : Q ≤ 1) (hε : 0 ≤ ε) :
    let S := liftScale lam v h K
    let Kb := (S + 2 * π * r) * (B + σ / 2 * Real.sqrt (K * M₁) * (B ^ 2 + 1))
    let s₃ := Kb ^ 3 * Real.sqrt ((K : ℝ) ^ 3 * m₄)
    let s₄ := Kb ^ 4 * ((K : ℝ) ^ 2 * m₄)
    let τ₁ := (S ^ 2 * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| * (σ / 2) + 2 / 9 * S ^ 3 * B ^ 3) *
      Real.sqrt ((K : ℝ) ^ 3 * m₄)
    let τ₂ := S * (σ / 2) * (B ^ 2 + 1) * K * Real.exp (S * (σ / 2) * (B ^ 2 + 1) * (K * M₁))
    let β₀ := S * Real.sqrt (K * M₁) * B + S * (σ / 2 * (K * M₁)) * (B ^ 2 + 1)
    let β₁ := 2 * π * (Real.sqrt (K * M₁) * B + σ / 2 * (K * M₁) * (B ^ 2 + 1))
    0 ≤ s₃ → θ * s₃ ≤ 6 → s₄ ≤ Q →
    τ₁ + τ₂ * Real.exp (c * u₁ ^ 2) ≤ c * (2 * π ^ 2 * gA) * r ^ 2 / 4 →
    Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 4)) ≤ ε →
    Real.exp τ₁ * Real.exp (τ₂ * Real.exp (c * u₁ ^ 2)) *
        (Real.exp (-(c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄))))) *
          (π / (2 * π ^ 2 * v)) ^ ((K : ℝ) / 2)) ≤ ε →
    Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d *
        Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) ≤ ε →
    relXBound ν d θ B c u₁ n v lam gA r σ M₁ m₄ h K ≤
      (2 * Real.exp 3 * Q + Real.exp 1 / θ ^ (d + 1)) * (π / (2 * π ^ 2 * lam)) ^ ((K : ℝ) / 2) +
        ε * ((π / (c * (2 * π ^ 2 * gA) / 2)) ^ ((K : ℝ) / 2) + 1 +
          (π / (π ^ 2 * lam / 2)) ^ ((K : ℝ) / 2)) := by
  intro S Kb s₃ s₄ τ₁ τ₂ β₀ β₁ hs₃0 h3 h4 hτ hεr hεP hεd
  have hθ0 : 0 < θ := by linarith
  have hs₃ : s₃ ≤ 6 := by nlinarith
  have hs₄0 : 0 ≤ s₄ := by
    have : 0 ≤ Kb ^ 4 := by positivity
    exact mul_nonneg this (by positivity)
  set X1 := (π / (2 * π ^ 2 * lam)) ^ ((K : ℝ) / 2)
  set X2 := (π / (c * (2 * π ^ 2 * gA) / 2)) ^ ((K : ℝ) / 2)
  set Xv := (π / (2 * π ^ 2 * (v : ℝ))) ^ ((K : ℝ) / 2)
  set X4 := (π / (π ^ 2 * lam / 2)) ^ ((K : ℝ) / 2)
  have hX1 : 0 ≤ X1 := Real.rpow_nonneg (by positivity) _
  have hX2 : 0 ≤ X2 := Real.rpow_nonneg (by positivity) _
  have hX4 : 0 ≤ X4 := Real.rpow_nonneg (by positivity) _
  -- first term
  have e1 : Real.exp (s₃ / 6 + 2 * s₄) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp (θ * s₃ / 6) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have T1 : (2 * s₄ * Real.exp (s₃ / 6 + 2 * s₄) + Real.exp (θ * s₃ / 6) / θ ^ (d + 1)) * X1 ≤
      (2 * Real.exp 3 * Q + Real.exp 1 / θ ^ (d + 1)) * X1 := by
    apply mul_le_mul_of_nonneg_right _ hX1
    have : 2 * s₄ * Real.exp (s₃ / 6 + 2 * s₄) ≤ 2 * Real.exp 3 * Q := by
      have := mul_le_mul h4 e1 (Real.exp_pos _).le (by linarith)
      nlinarith
    have : Real.exp (θ * s₃ / 6) / θ ^ (d + 1) ≤ Real.exp 1 / θ ^ (d + 1) :=
      div_le_div_of_nonneg_right e2 (by positivity)
    linarith
  -- second term
  set G := Real.exp τ₁ * Real.exp (τ₂ * Real.exp (c * u₁ ^ 2))
  have hG : G ≤ Real.exp (c * (2 * π ^ 2 * gA) * r ^ 2 / 4) := by
    simp only [G]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hτ
  have hG0 : 0 ≤ G := by positivity
  have T2a : G * (Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 2)) * X2) ≤ ε * X2 := by
    have : G * Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 2)) ≤ ε := by
      calc G * Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 2)) ≤
            Real.exp (c * (2 * π ^ 2 * gA) * r ^ 2 / 4) * Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le
        _ = Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 4)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ ε := hεr
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right this hX2
  have T3 : Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d *
      (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * X4) ≤ ε * X4 := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hεd hX4
  have hsplit : G * (Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 2)) * X2 +
      Real.exp (-(c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄))))) * Xv) =
      G * (Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 2)) * X2) +
      G * (Real.exp (-(c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄))))) * Xv) := by ring
  have hdef : relXBound ν d θ B c u₁ n v lam gA r σ M₁ m₄ h K =
      (2 * s₄ * Real.exp (s₃ / 6 + 2 * s₄) + Real.exp (θ * s₃ / 6) / θ ^ (d + 1)) * X1 +
      G * (Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 2)) * X2 +
        Real.exp (-(c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄))))) * Xv) +
      Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d *
        (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * X4) := rfl
  rw [hdef, hsplit]
  linarith [T1, T2a, T3, hεP]


end Section811
end OrdinaryWildThreeHalves
