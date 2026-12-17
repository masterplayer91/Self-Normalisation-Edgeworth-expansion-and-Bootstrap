/-
  The lift bound per intersection with the fourth-moment plateau (`lift_rows_boundP_d`),
  packaged as `LiftRowsHypP`, split into a **relative** part (a factor times the Gaussian
  orthant mass, which `orthantMass_eq_obs` identifies with the standard-Gaussian intersection
  probability) and an **absolute** smoothing part.
-/
import SelfNormalized.Section814LiftConc
import SelfNormalized.Section814LiftJ

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open SelfNormalized.GaussianOrthant

/-- Hypotheses of `lift_rows_bound_d` for lift rows `A, R` and thresholds `t`. -/
structure LiftRowsHypP (ν : ProbabilityMeasure ℝ) (B : ℝ) (d : ℕ) (θ T c u₁ : ℝ) {k n : ℕ}
    (A R : Fin k → Vec n) (t : Vec k) where
  hd : 1 ≤ d
  hθ : 1 ≤ θ
  hc : 0 ≤ c
  hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
    ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2)))
  v : ℝ≥0
  hv : v ≠ 0
  Rm : Matrix (Fin k) (Fin k) ℝ
  H : Matrix (Fin k) (Fin k) ℝ
  rs : ∀ i j, Rm i j = Rm j i
  hs : ∀ i j, H i j = H j i
  hinv : H * Rm = 1
  cH : ℝ
  BH : ℝ
  KR : ℝ
  κR : ℝ
  hcH : 0 < cH
  hBH : 0 ≤ BH
  hKR : 0 ≤ KR
  hκR : 0 < κR
  hlo : ∀ z, cH * (∑ i, (z i) ^ 2) ≤ bil H z z
  hhi : ∀ z, bil H z z ≤ BH * (∑ i, (z i) ^ 2)
  hr : ∀ z, bil Rm z z ≤ KR * (∑ i, (z i) ^ 2)
  hrlo : ∀ z, κR * (∑ i, (z i) ^ 2) ≤ bil Rm z z
  h : ℝ
  ht : ∀ i, |t i| ≤ h
  hRQ : ∀ a, bil Rm a a = qf (liftCov ν A R) a + v * ∑ j, a j ^ 2
  hC : ∀ j, 0 < liftCov ν A R j j
  δs : ℝ
  hδs : 0 < δs
  ρA : ℝ
  ρR : ℝ
  gA : ℝ
  lam : ℝ
  r : ℝ
  ρAi : Fin n → ℝ
  ρRi : Fin n → ℝ
  hρA : 0 < ρA
  hρR : 0 ≤ ρR
  hρAi : ∀ i, 0 ≤ ρAi i
  hρRi : ∀ i, 0 ≤ ρRi i
  hA : ∀ i, ∑ j, A j i ^ 2 ≤ ρA ^ 2
  hR : ∀ i, ∑ j, R j i ^ 2 ≤ ρR ^ 2
  hAi : ∀ i, ∑ j, A j i ^ 2 ≤ ρAi i ^ 2
  hRi : ∀ i, ∑ j, R j i ^ 2 ≤ ρRi i ^ 2
  hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2
  hcg : 0 < c * (2 * π ^ 2 * gA)
  hlam : 0 < lam
  hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x
  hr0 : 0 ≤ r
  Q4 : ℝ
  hQ4 : 0 < Q4
  hA4 : ∑ i, (∑ j, A j i ^ 2) ^ 2 ≤ Q4
  hT : Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ))) * ρA ≤ T
  hsB : Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ))) * ρA * B ≤ 1
  hb : ∀ i, (Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
    (ρAi i * B + ρRi i * (B ^ 2 + 1)) ≤ 1 / 4
  hsmall : (∑ i, ((Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
      (ρAi i * B + ρRi i * (B ^ 2 + 1))) ^ 3) / 6 +
    ∑ i, ((Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
      (ρAi i * B + ρRi i * (B ^ 2 + 1))) ^ 4 ≤ 1

namespace LiftRowsHypP

variable {ν : ProbabilityMeasure ℝ} {B : ℝ} {d : ℕ} {θ T c u₁ : ℝ} {k n : ℕ}
  {A R : Fin k → Vec n} {t : Vec k}

/-- The width scale `S`. -/
def S (L : LiftRowsHypP ν B d θ T c u₁ A R t) : ℝ :=
  Real.sqrt (2 * ((L.BH / L.κR) * ((k : ℝ) * L.h ^ 2) + (k : ℝ)))

/-- The per-row sizes `bᵢ`. -/
def b (L : LiftRowsHypP ν B d θ T c u₁ A R t) : Fin n → ℝ :=
  fun i => (L.S + 2 * π * L.r) * (L.ρAi i * B + L.ρRi i * (B ^ 2 + 1))

/-- The explicit error of `lift_rows_boundP_d`. -/
def err (L : LiftRowsHypP ν B d θ T c u₁ A R t) : ℝ :=
  bandErrorUP_d ν d θ B c u₁ (k := k) L.v L.S L.r (2 * π ^ 2 * L.gA) L.lam (u₁ ^ 2 * L.gA ^ 2 / (4 * L.Q4))
      (L.S * L.ρA * B + L.S * L.ρR * (B ^ 2 + 1)) (2 * π * (L.ρA * B + L.ρR * (B ^ 2 + 1)))
      L.ρAi L.ρRi L.b *
      (2 * Real.exp (L.KR / 2) * Real.exp (1 + L.BH / 2) * Real.sqrt (π / (L.cH / 2))) ^ k *
      gaussianOrthantMass L.H t +
    (Real.sqrt (∑ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ L.δs}) +
      k * (L.v / L.δs ^ 2)) +
    Real.sqrt (∫ x, edgeρd ν d x ^ 2
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) *
      (Real.sqrt (∑ j, 2 * L.δs / Real.sqrt (2 * π * liftCov ν A R j j)) + k * (L.v / L.δs ^ 2))

theorem bound (L : LiftRowsHypP ν B d θ T c u₁ A R t) (weights : weightClass ν B) (hB : 0 ≤ B) :
    |(sample ν n).real (liftVec A R ⁻¹' orthant t) -
        ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρd ν d x
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤ L.err :=
  lift_rows_boundP_d weights hB L.hd L.hθ L.hc L.hdamp A R L.hv L.Rm L.H L.rs L.hs L.hinv L.hcH
    L.hBH L.hKR L.hκR L.hlo L.hhi L.hr L.hrlo t L.h L.ht L.hRQ L.hC L.hδs L.ρAi L.ρRi L.hρA L.hρR
    L.hρAi L.hρRi L.hA L.hR L.hAi L.hRi L.hgA L.hcg L.hlam L.hqf L.hr0 L.hQ4 L.hA4 L.hT L.hsB L.hb L.hsmall

end LiftRowsHypP

namespace LiftRowsHypP

variable {ν : ProbabilityMeasure ℝ} {B : ℝ} {d : ℕ} {θ T c u₁ : ℝ} {k n : ℕ}
  {A R : Fin k → Vec n} {t : Vec k}

/-- The relative factor (band error) of the lift bound. -/
def relX (L : LiftRowsHypP ν B d θ T c u₁ A R t) : ℝ :=
  bandErrorUP_d ν d θ B c u₁ (k := k) L.v L.S L.r (2 * π ^ 2 * L.gA) L.lam (u₁ ^ 2 * L.gA ^ 2 / (4 * L.Q4))
      (L.S * L.ρA * B + L.S * L.ρR * (B ^ 2 + 1)) (2 * π * (L.ρA * B + L.ρR * (B ^ 2 + 1)))
      L.ρAi L.ρRi L.b

/-- The per-coordinate comparison constant. -/
def relK (L : LiftRowsHypP ν B d θ T c u₁ A R t) : ℝ :=
  2 * Real.exp (L.KR / 2) * Real.exp (1 + L.BH / 2) * Real.sqrt (π / (L.cH / 2))

/-- The absolute (smoothing) part of the lift bound. -/
def absP (L : LiftRowsHypP ν B d θ T c u₁ A R t) : ℝ :=
  (Real.sqrt (∑ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ L.δs}) +
      k * (L.v / L.δs ^ 2)) +
    Real.sqrt (∫ x, edgeρd ν d x ^ 2
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) *
      (Real.sqrt (∑ j, 2 * L.δs / Real.sqrt (2 * π * liftCov ν A R j j)) + k * (L.v / L.δs ^ 2))

theorem err_eq (L : LiftRowsHypP ν B d θ T c u₁ A R t) :
    L.err = L.relX * L.relK ^ k * gaussianOrthantMass L.H t + L.absP := by
  unfold err relX relK absP; ring

theorem relK_nonneg (L : LiftRowsHypP ν B d θ T c u₁ A R t) : 0 ≤ L.relK := by
  unfold relK; positivity

end LiftRowsHypP

theorem qf_single {k : ℕ} (C : Fin k → Fin k → ℝ) (j : Fin k) : qf C (Pi.single j 1) = C j j := by
  unfold qf
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp

namespace LiftRowsHypP

variable {ν : ProbabilityMeasure ℝ} {B : ℝ} {d : ℕ} {θ T c u₁ : ℝ} {k n : ℕ}
  {A R : Fin k → Vec n} {t : Vec k}

theorem lam_le_diag (L : LiftRowsHypP ν B d θ T c u₁ A R t) (j : Fin k) :
    L.lam ≤ liftCov ν A R j j := by
  have h := L.hqf (Pi.single j 1)
  rw [qf_single] at h
  have e : ∑ i, (Pi.single j (1 : ℝ) : Fin k → ℝ) i ^ 2 = 1 := by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp
  rw [e, mul_one] at h; exact h

theorem T_nonneg (L : LiftRowsHypP ν B d θ T c u₁ A R t) : 0 ≤ T :=
  le_trans (mul_nonneg (Real.sqrt_nonneg _) L.hρA.le) L.hT

/-- **The absolute part, explicitly**, for standardized lift columns. -/
theorem absP_le (L : LiftRowsHypP ν B d θ T c u₁ A R t) (weights : weightClass ν B)
    (hc : 0 < c) (hA1 : ∀ j, ∑ i, A j i ^ 2 = 1) {m₄ : ℝ} (hm : 0 < m₄)
    (h4 : ∀ j, ∑ i, A j i ^ 4 ≤ m₄) {M2 : ℝ}
    (hM2 : ∫ x, edgeρd ν d x ^ 2
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤ M2) :
    L.absP ≤ (Real.sqrt (k * (Real.exp (1 / 2) * (L.δs / Real.sqrt c +
        Real.exp (-(c * (u₁ ^ 2 / (4 * m₄))))))) + k * (L.v / L.δs ^ 2)) +
      Real.sqrt M2 * (Real.sqrt (k * (2 * L.δs / Real.sqrt (2 * π * L.lam))) +
        k * (L.v / L.δs ^ 2)) := by
  unfold absP
  have hconc : ∀ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ L.δs} ≤
      Real.exp (1 / 2) * (L.δs / Real.sqrt c + Real.exp (-(c * (u₁ ^ 2 / (4 * m₄))))) := fun j => by
    have h := lift_concentration4 ν weights (A j) (R j) hc L.T_nonneg L.hdamp
      (by rw [hA1 j]; norm_num) hm (h4 j) L.hδs (t j)
    simp only [hA1 j, mul_one, one_pow] at h
    exact h
  have h1 : ∑ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ L.δs} ≤
      k * (Real.exp (1 / 2) * (L.δs / Real.sqrt c + Real.exp (-(c * (u₁ ^ 2 / (4 * m₄)))))) := by
    calc _ ≤ ∑ _j : Fin k, Real.exp (1 / 2) * (L.δs / Real.sqrt c + Real.exp (-(c * (u₁ ^ 2 / (4 * m₄))))) :=
          sum_le_sum fun j _ => hconc j
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ j, 2 * L.δs / Real.sqrt (2 * π * liftCov ν A R j j) ≤
      k * (2 * L.δs / Real.sqrt (2 * π * L.lam)) := by
    calc _ ≤ ∑ _j : Fin k, 2 * L.δs / Real.sqrt (2 * π * L.lam) := sum_le_sum fun j _ => by
          have hl := L.hlam
          have hd := L.lam_le_diag j
          have hδ := L.hδs
          apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
          exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs1 := Real.sqrt_le_sqrt h1
  have hs2 := Real.sqrt_le_sqrt h2
  have hM : Real.sqrt (∫ x, edgeρd ν d x ^ 2
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) ≤ Real.sqrt M2 :=
    Real.sqrt_le_sqrt hM2
  have hv : 0 ≤ (k : ℝ) * (L.v / L.δs ^ 2) := by have := L.hδs; positivity
  have hq : 0 ≤ Real.sqrt (∑ j, 2 * L.δs / Real.sqrt (2 * π * liftCov ν A R j j)) + k * (L.v / L.δs ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) hv
  have h3 := mul_le_mul hM (add_le_add_right hs2 _) hq (Real.sqrt_nonneg _)
  linarith

end LiftRowsHypP

/-- **Relative per-intersection lift error.** If the regularized lift covariance of `J` factors
through `A''` (`Rm = (A'' A''ᵀ)_{JJ}`), the lift error of `J` is at most
`E · C^{|J|} · P(∀ j ∈ J, s ≤ (A'' g)_j) + a`. -/
theorem lift_rel_J {p : ℕ} {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) {d : ℕ} {θ T c u₁ : ℝ} {n : ℕ} (y : Rows n p) (s : ℝ) (J : Finset (Fin p))
    (L : LiftRowsHypP ν B d θ T c u₁ (liftA y (enumJ J)) (liftR y (enumJ J) s) (fun _ => s))
    (A'' : Matrix (Fin p) (Fin p) ℝ)
    (hRm : ∀ j l, L.Rm j l = ∑ m, A'' (enumJ J j) m * A'' (enumJ J l) m) (pd : L.Rm.PosDef)
    {E C a : ℝ} (hE0 : 0 ≤ E) (hE : L.relX ≤ E) (hC : L.relK ≤ C) (ha : L.absP ≤ a) :
    |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
        orthant (fun _ => s)) - edgeWd ν d y s J| ≤
      E * (C ^ J.card * (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}) + a := by
  have hb := L.bound weights hB
  rw [L.err_eq] at hb
  have hG : gaussianOrthantMass L.H (fun _ => s) =
      (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j} :=
    orthantMass_eq_obs A'' J L.H L.Rm hRm pd L.hinv s
  rw [hG] at hb
  have hG0 : 0 ≤ (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j} := measureReal_nonneg
  have hK0 := L.relK_nonneg
  have h1 : L.relX * L.relK ^ J.card ≤ E * C ^ J.card :=
    mul_le_mul hE (pow_le_pow_left₀ hK0 hC _) (pow_nonneg hK0 _) hE0
  have h2 : L.relX * L.relK ^ J.card * (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j} ≤
      E * C ^ J.card * (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j} :=
    mul_le_mul_of_nonneg_right h1 hG0
  unfold edgeWd
  calc _ ≤ _ := hb
    _ ≤ E * C ^ J.card * (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j} + a := by linarith
    _ = _ := by ring

/-- **The `hJ` input of `exactRest_le`** from uniform relative per-intersection data. -/
theorem hJ_of_rel {p : ℕ} {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) {d : ℕ} {θ T c u₁ : ℝ} {n : ℕ} (y : Rows n p) (s : ℝ) (S : Finset (Fin p))
    (k : ℕ) (A'' : Matrix (Fin p) (Fin p) ℝ) {E C a : ℝ} (hE0 : 0 ≤ E)
    (hyp : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      ∃ L : LiftRowsHypP ν B d θ T c u₁ (liftA y (enumJ J)) (liftR y (enumJ J) s) (fun _ => s),
        (∀ j l, L.Rm j l = ∑ m, A'' (enumJ J j) m * A'' (enumJ J l) m) ∧ L.Rm.PosDef ∧
        L.relX ≤ E ∧ L.relK ≤ C ∧ L.absP ≤ a) :
    ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤
        E * (C ^ J.card * (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}) + a :=
  fun J hJ hc => by
    obtain ⟨L, hRm, pd, hE, hC, ha⟩ := hyp J hJ hc
    exact lift_rel_J weights hB y s J L A'' hRm pd hE0 hE hC ha

example {k : ℕ} : @SelfNormalized.GaussianOrthant.gaussianOrthantMass k =
    @WildOrthantGeometry.gaussianOrthantMass k := rfl

end Section811
end OrdinaryWildThreeHalves
