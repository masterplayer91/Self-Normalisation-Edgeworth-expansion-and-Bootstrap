/-
  Explicit bound for the strip-at-max sieve error `exactErr2`: it is at most `stripMax` plus the
  per-intersection error `exactErrD`, hence (via `exactErrD_le`) at most `stripMax` plus the
  dimension-free count-mgf bounds.
-/
import SelfNormalized.Section813ExactErr
import SelfNormalized.Section812StripMax

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

theorem liftOnly_le_liftErrD (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ)
    (S : Finset (Fin p)) (Elift : Finset (Fin p) → ℝ) (J : Finset (Fin p)) :
    liftOnly S Elift J ≤ liftErrD ν y s S Elift J := by
  unfold liftOnly liftErrD
  split_ifs
  · linarith [abs_nonneg (stripE ν y s J)]
  · exact le_rfl

theorem exactErr2_le_D (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ)
    (S : Finset (Fin p)) (k : ℕ) (A' : Matrix (Fin p) (Fin p) ℝ) (Elift : Finset (Fin p) → ℝ) :
    exactErr2 ν d y s S k A' Elift ≤ stripMax ν y s S + exactErrD ν d y s S k A' Elift := by
  unfold exactErr2 exactErrD
  have : ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, liftOnly S Elift J ≤
      ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        liftErrD ν y s S Elift J :=
    sum_le_sum fun i _ => sum_le_sum fun J _ => liftOnly_le_liftErrD ν y s S Elift J
  have := topS_le S (edgeCJd ν d y s) (k + 1)
  linarith

/-- **Explicit bound for `exactErr2`.** -/
theorem exactErr2_le (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (p + 1)) (s : ℝ)
    (S : Finset (Fin (p + 1))) (k : ℕ) (A' A'' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (Elift : Finset (Fin (p + 1)) → ℝ)
    {Kq σ0 η δ z c : ℝ} (H : LiftFactorHyp ν y s A' Kq σ0 η δ) (hz : 0 < z) (hc : 0 < c)
    {Kq' σ0' C η' δ' E a : ℝ} (hσ0' : 0 < σ0') (hdiag' : ∀ j, σ0' ^ 2 ≤ ∑ m, A'' j m ^ 2)
    (hspec' : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A'' j l) ^ 2 ≤ Kq' * ∑ j, u j ^ 2)
    (hK' : 0 < Kq') (hC : 0 ≤ C) (ep' : 0 < η') (hδ' : 0 < δ') (hE : 0 ≤ E) (ha : 0 ≤ a)
    (central' : η' ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A'' id g j ≤ s - δ'})
    (hJ : ∀ J, J ⊆ S → J.card ≤ k + 1 → |stripE ν y s J| + |Elift J| ≤
      E * (C ^ J.card * (stdPi (Fin (p + 1))).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}) + a) :
    exactErr2 ν d y s S k A' Elift ≤ stripMax ν y s S +
      (2 * (E * exp (((1 + C) ^ (Kq' / σ0' ^ 2) - 1) * (-log η')) + a * ((p : ℝ) + 2) ^ (k + 1)) +
      (c * ∫ x, (cubW ν x + highW ν d x) ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) +
        c⁻¹ * exp ((((1 + z) ^ 2) ^ (Kq / σ0 ^ 2) - 1) * (-log η))) / (2 * z ^ (k + 1)) +
      2 * (exp (((1 + z) ^ (Kq / σ0 ^ 2) - 1) * (-log η)) / z ^ (k + 1))) := by
  have h1 := exactErr2_le_D ν d y s S k A' Elift
  have h2 := exactErrD_le ν d y s S k A' A'' Elift H hz hc hσ0' hdiag' hspec' hK' hC ep' hδ' hE ha
    central' hJ
  linarith

end Section811
end OrdinaryWildThreeHalves
