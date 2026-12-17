/-
  Comparison of the lifted Gaussian intersection probability (sample lift covariance, block `J`)
  with the **population** one (`R ⪯ K I`, `κ I ⪯ R`), via Debraj's
  `gaussian_orthant_relative_precision` and `precision_error_of_gram`: when the Gram discrepancy
  on the block is at most `δ λ_P` with `16 δ (-log g₀ + 2|J| log √2) ≤ 1`, the sample orthant mass is
  at most three times the population one. This puts the Bonferroni sieve on the population factor
  (spectral bound `K`, uniform in `p`) instead of the sample one (spectral norm up to `p/n`).
-/
import SelfNormalized.Section814LiftEmpty

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open SelfNormalized.GaussianOrthant

example {k : ℕ} : @SelfNormalized.GaussianOrthant.bil k = @WildOrthantGeometry.bil k := rfl

/-- **Sample-to-population orthant comparison** on one block. -/
theorem orthant_sample_le_pop {k : ℕ} (S F Rp : Matrix (Fin k) (Fin k) ℝ)
    (ss : ∀ i j, S i j = S j i) (sinv : F * S = 1) (rs : ∀ i j, Rp i j = Rp j i)
    {lamP KP δ : ℝ} (hlP : 0 < lamP) (hKP : 0 < KP)
    (rl : ∀ z, lamP * (∑ i, (z i) ^ 2) ≤ bil Rp z z) (ru : ∀ z, bil Rp z z ≤ KP * (∑ i, (z i) ^ 2))
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 16) (gram : gramDiscrepancy S Rp ≤ δ * lamP) (t : Vec k) {h : ℝ}
    (h0 : 0 ≤ h) (ht : ∀ i, |t i| ≤ h)
    (price : 16 * δ * ((lamP⁻¹ * ((k : ℝ) * (h + 1) ^ 2)) / 2 + k * Real.log (Real.sqrt (π / (KP⁻¹ / 2))) +
      2 * (k : ℝ) * Real.log (Real.sqrt 2)) ≤ 1) :
    gaussianOrthantMass F t ≤ 3 * gaussianOrthantMass (Rp⁻¹ : Matrix (Fin k) (Fin k) ℝ) t := by
  obtain ⟨pinv, psym, plo, phi⟩ := covariance_precision_bounds Rp rs hlP hKP rl ru
  have hrel : ∀ z, |bil F z z - bil (Rp⁻¹ : Matrix (Fin k) (Fin k) ℝ) z z| ≤
      (2 * δ) * bil (Rp⁻¹ : Matrix (Fin k) (Fin k) ℝ) z z := fun z => by
    have := precision_error_of_gram Rp (Rp⁻¹) S F rs ss pinv sinv hlP rl d0 (by linarith) gram z
    simpa [mul_assoc] using this
  set g := gaussianOrthantMass (Rp⁻¹ : Matrix (Fin k) (Fin k) ℝ) t
  have hfloor := gaussian_orthant_floor (Rp⁻¹ : Matrix (Fin k) (Fin k) ℝ) (inv_pos.mpr hKP)
    (inv_pos.mpr hlP).le h0 plo phi t ht
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hfloor
  have hlog : -Real.log g ≤ (lamP⁻¹ * ((k : ℝ) * (h + 1) ^ 2)) / 2 +
      k * Real.log (Real.sqrt (π / (KP⁻¹ / 2))) := by
    have hl := Real.log_le_log (by positivity) hfloor
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_pow] at hl
    linarith
  have hpr : 8 * (2 * δ) * (-Real.log g + 2 * (k : ℝ) * Real.log (Real.sqrt 2)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (add_le_add_right hlog (2 * (k : ℝ) * Real.log (Real.sqrt 2)))
      (by positivity : (0:ℝ) ≤ 16 * δ)
    linarith
  have main := WildOrthantGeometry.gaussian_orthant_relative_precision (Rp⁻¹ : Matrix (Fin k) (Fin k) ℝ) F
    (inv_pos.mpr hKP) plo (by positivity) (by linarith) hrel t hpr
  have h1 : gaussianOrthantMass F t - g ≤
      2 * (8 * (2 * δ) * (-Real.log g + 2 * (k : ℝ) * Real.log (Real.sqrt 2))) * g := (abs_le.mp main).2
  have h2 := mul_le_mul_of_nonneg_right hpr hg0.le
  have h3 : 2 * (8 * (2 * δ) * (-Real.log g + 2 * (k : ℝ) * Real.log (Real.sqrt 2))) * g =
      2 * (8 * (2 * δ) * (-Real.log g + 2 * (k : ℝ) * Real.log (Real.sqrt 2)) * g) := by ring
  linarith only [h1, h2, h3]

/-- The `J`-block of the population Gram matrix of a factor `A''`. -/
def popBlock {p : ℕ} (A'' : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) :
    Matrix (Fin J.card) (Fin J.card) ℝ :=
  fun j l => ∑ m, A'' (enumJ J j) m * A'' (enumJ J l) m

theorem popBlock_symm {p : ℕ} (A'' : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (j l : Fin J.card) :
    popBlock A'' J j l = popBlock A'' J l j := by
  unfold popBlock; exact sum_congr rfl fun m _ => mul_comm _ _

set_option maxHeartbeats 1000000 in
/-- **The `hJ` input on the population sieve.** As `hJ_of_data`, but the Gaussian intersection
probabilities are those of a population factor `A''` (block spectral window `[λ_P, K_P]`), reached
from the sample lift covariance through a Gram-discrepancy bound on every retained block. -/
theorem hJ_of_data_pop {p : ℕ} {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) {d : ℕ} {θ T c u₁ : ℝ} {n : ℕ} (y : Rows n p) (s : ℝ) (S : Finset (Fin p))
    (k : ℕ) (hd : 1 ≤ d) (hθ : 1 ≤ θ) (hc : 0 < c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (v : ℝ≥0) (hv : v ≠ 0) (A'' : Matrix (Fin p) (Fin p) ℝ) {lamP KP δ : ℝ} (hlP : 0 < lamP)
    (hKP : 0 < KP)
    (hpop : ∀ J, J ⊆ S → J.card ≤ k + 1 → ∀ z : Fin J.card → ℝ,
      lamP * (∑ i, (z i) ^ 2) ≤ bil (popBlock A'' J) z z ∧ bil (popBlock A'' J) z z ≤ KP * (∑ i, (z i) ^ 2))
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 16)
    (hgramP : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      gramDiscrepancy (regCov (liftCov ν (liftA y (enumJ J)) (liftR y (enumJ J) s)) v) (popBlock A'' J) ≤
        δ * lamP)
    (hprice : ∀ K, K ≤ k + 1 → 16 * δ * ((lamP⁻¹ * ((K : ℝ) * (|s| + 1) ^ 2)) / 2 +
      K * Real.log (Real.sqrt (π / (KP⁻¹ / 2))) + 2 * (K : ℝ) * Real.log (Real.sqrt 2)) ≤ 1)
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
    (ha : ∀ K, 1 ≤ K → K ≤ k + 1 → absBound c u₁ m₄ δs v (lam K) M2 K ≤ a) (ha0 : 0 ≤ a) :
    ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤
        (3 * E) * ((C₁ * C₂) ^ J.card * (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}) + a := by
  intro J hJS hJk
  rcases Nat.eq_zero_or_pos J.card with h0 | hpos
  · have hJ0 : J = ∅ := Finset.card_eq_zero.mp h0
    subst hJ0
    rw [lift_empty weights hB d y s]
    have : 0 ≤ (3 * E) * ((C₁ * C₂) ^ (∅ : Finset (Fin p)).card *
        (stdPi (Fin p)).real {g | ∀ j ∈ (∅ : Finset (Fin p)), s ≤ subObs A'' id g j}) := by
      simp only [Finset.card_empty, pow_zero, one_mul]
      exact mul_nonneg (by linarith) measureReal_nonneg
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
  -- population comparison
  set Rp := popBlock A'' J
  have rl : ∀ z, lamP * (∑ i, (z i) ^ 2) ≤ bil Rp z z := fun z => (hpop J hJS hJk z).1
  have ru : ∀ z, bil Rp z z ≤ KP * (∑ i, (z i) ^ 2) := fun z => (hpop J hJS hJk z).2
  have hcmp := orthant_sample_le_pop L.Rm L.H Rp L.rs L.hinv (popBlock_symm A'' J) hlP hKP rl ru d0 d1
    (hgramP J hJS hJk) (fun _ => s) (abs_nonneg s) ht (hprice K hJk)
  obtain ⟨pinv, _, _, _⟩ := covariance_precision_bounds Rp (popBlock_symm A'' J) hlP hKP rl ru
  have pd : Rp.PosDef := posDef_of_bil (popBlock_symm A'' J) hlP rl
  have hG : gaussianOrthantMass (Rp⁻¹ : Matrix (Fin K) (Fin K) ℝ) (fun _ => s) =
      (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j} :=
    orthantMass_eq_obs A'' J (Rp⁻¹) Rp (fun j l => rfl) pd pinv s
  have hb := L.bound weights hB
  rw [L.err_eq] at hb
  set P := (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}
  have hP0 : 0 ≤ P := measureReal_nonneg
  have hGL : gaussianOrthantMass L.H (fun _ => s) ≤ 3 * P := by rw [← hG]; exact hcmp
  have hK0 := L.relK_nonneg
  have hG0 : 0 ≤ gaussianOrthantMass L.H (fun _ => s) :=
    div_nonneg (setIntegral_nonneg (WildOrthantGeometry.orthant_meas _) fun y _ => (Real.exp_pos _).le)
      (integral_nonneg fun y => (Real.exp_pos _).le)
  have hRHS : 0 ≤ (3 * E) * ((C₁ * C₂) ^ K * P) := by
    have : 0 ≤ C₁ * C₂ := mul_nonneg hC₁ (le_trans hK0 hrelK)
    positivity
  unfold edgeWd
  by_cases hX0 : 0 ≤ L.relX
  · have h1 : L.relX * L.relK ^ K * gaussianOrthantMass L.H (fun _ => s) ≤
        L.relX * L.relK ^ K * (3 * P) :=
      mul_le_mul_of_nonneg_left hGL (mul_nonneg hX0 (pow_nonneg hK0 _))
    have h2 : L.relX * L.relK ^ K ≤ E * C₁ ^ K * C₂ ^ K :=
      mul_le_mul hrelX (pow_le_pow_left₀ hK0 hrelK K) (pow_nonneg hK0 _)
        (mul_nonneg hE0 (pow_nonneg hC₁ _))
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 3 * P)
    have e : E * C₁ ^ K * C₂ ^ K * (3 * P) = (3 * E) * ((C₁ * C₂) ^ K * P) := by rw [mul_pow]; ring
    linarith only [hb, h1, h3, e, habs]
  · push_neg at hX0
    have h1 : L.relX * L.relK ^ K * gaussianOrthantMass L.H (fun _ => s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hX0.le (pow_nonneg hK0 _)) hG0
    linarith only [hb, h1, habs, hRHS]

end Section811
end OrdinaryWildThreeHalves
