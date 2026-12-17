/-
  The lift bound per intersection (`lift_rows_bound_d`, Lemma 8.11.2 at order `d`) packaged as a
  hypothesis structure `LiftRowsHyp`, with its explicit error `LiftRowsHyp.err`; `hlift_of_rows`
  produces the `hlift` input of the retained chain (`RetainedLinHyp.hlift`) with
  `Elift J ≥ err` for every retained intersection `J`.
-/
import SelfNormalized.Section811OrderDLift
import SelfNormalized.Section814Retained

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open SelfNormalized.GaussianOrthant

/-- Hypotheses of `lift_rows_bound_d` for lift rows `A, R` and thresholds `t`. -/
structure LiftRowsHyp (ν : ProbabilityMeasure ℝ) (B : ℝ) (d : ℕ) (θ T c u₁ : ℝ) {k n : ℕ}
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
  hcg : 0 < c * (4 * π ^ 2 * gA)
  hlam : 0 < lam
  hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x
  hr0 : 0 ≤ r
  hT : Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ))) * ρA ≤ T
  hsB : Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ))) * ρA * B ≤ 1
  hb : ∀ i, (Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
    (ρAi i * B + ρRi i * (B ^ 2 + 1)) ≤ 1 / 4
  hsmall : (∑ i, ((Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
      (ρAi i * B + ρRi i * (B ^ 2 + 1))) ^ 3) / 6 +
    ∑ i, ((Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ))) + 2 * π * r) *
      (ρAi i * B + ρRi i * (B ^ 2 + 1))) ^ 4 ≤ 1

namespace LiftRowsHyp

variable {ν : ProbabilityMeasure ℝ} {B : ℝ} {d : ℕ} {θ T c u₁ : ℝ} {k n : ℕ}
  {A R : Fin k → Vec n} {t : Vec k}

/-- The width scale `S`. -/
def S (L : LiftRowsHyp ν B d θ T c u₁ A R t) : ℝ :=
  Real.sqrt (2 * ((L.BH / L.κR) * ((k : ℝ) * L.h ^ 2) + (k : ℝ)))

/-- The per-row sizes `bᵢ`. -/
def b (L : LiftRowsHyp ν B d θ T c u₁ A R t) : Fin n → ℝ :=
  fun i => (L.S + 2 * π * L.r) * (L.ρAi i * B + L.ρRi i * (B ^ 2 + 1))

/-- The explicit error of `lift_rows_bound_d`. -/
def err (L : LiftRowsHyp ν B d θ T c u₁ A R t) : ℝ :=
  bandErrorU_d ν d θ B c u₁ (k := k) L.v L.S L.r (4 * π ^ 2 * L.gA) L.lam (4 * π ^ 2 * L.ρA ^ 2)
      (L.S * L.ρA * B + L.S * L.ρR * (B ^ 2 + 1)) (2 * π * (L.ρA * B + L.ρR * (B ^ 2 + 1)))
      L.ρAi L.ρRi L.b *
      (2 * Real.exp (L.KR / 2) * Real.exp (1 + L.BH / 2) * Real.sqrt (π / (L.cH / 2))) ^ k *
      gaussianOrthantMass L.H t +
    (Real.sqrt (∑ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ L.δs}) +
      k * (L.v / L.δs ^ 2)) +
    Real.sqrt (∫ x, edgeρd ν d x ^ 2
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) *
      (Real.sqrt (∑ j, 2 * L.δs / Real.sqrt (2 * π * liftCov ν A R j j)) + k * (L.v / L.δs ^ 2))

theorem bound (L : LiftRowsHyp ν B d θ T c u₁ A R t) (weights : weightClass ν B) (hB : 0 ≤ B) :
    |(sample ν n).real (liftVec A R ⁻¹' orthant t) -
        ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρd ν d x
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤ L.err :=
  lift_rows_bound_d weights hB L.hd L.hθ L.hc L.hdamp A R L.hv L.Rm L.H L.rs L.hs L.hinv L.hcH
    L.hBH L.hKR L.hκR L.hlo L.hhi L.hr L.hrlo t L.h L.ht L.hRQ L.hC L.hδs L.ρAi L.ρRi L.hρA L.hρR
    L.hρAi L.hρRi L.hA L.hR L.hAi L.hRi L.hgA L.hcg L.hlam L.hqf L.hr0 L.hT L.hsB L.hb L.hsmall

end LiftRowsHyp

/-- **The `hlift` input from per-intersection lift hypotheses.** -/
theorem hlift_of_rows {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (d : ℕ) {θ T c u₁ : ℝ} {n : ℕ} (y : Rows n p) (s : ℝ) (S : Finset (Fin p)) (k : ℕ)
    (Elift : Finset (Fin p) → ℝ)
    (hyp : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      ∃ L : LiftRowsHyp ν B d θ T c u₁ (liftA y (enumJ J)) (liftR y (enumJ J) s) (fun _ => s),
        L.err ≤ Elift J) :
    ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤ Elift J := fun J hJ hc => by
  obtain ⟨L, hL⟩ := hyp J hJ hc
  exact (L.bound weights hB).trans hL

end Section811
end OrdinaryWildThreeHalves
