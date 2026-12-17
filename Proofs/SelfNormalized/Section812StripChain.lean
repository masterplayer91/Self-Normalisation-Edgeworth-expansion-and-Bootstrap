/-
  The order-`d` inner chain with the strip at the maximum level: `retained_full_d2`,
  `inner_shifted_d2`, `retained_lin_d2` (as the `_d` versions, with `exactErr2` in place of
  `exactErrD`).
-/
import SelfNormalized.Section812StripMax

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- **Retained fitted CDF at full dimension, order-`d` baseline.** -/
theorem retained_full_d2 {m : ℕ} (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (m + 1)) (s : ℝ)
    (S : Finset (Fin (m + 1))) (k : ℕ) (A A' B₀ B₁ Δ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {lam Bd : ℝ} (hl : 0 < lam) (Elift : Finset (Fin (m + 1)) → ℝ)
    (c : ℝ) (hS : S = keepColumns c y) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤ Elift J)
    (hcov₀ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * B₀ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hcov₁ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A' j l) ^ 2 =
      ∑ l, (∑ j, r j * B₁ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hΔ : ∀ j l, ∑ a, B₁ j a * B₁ l a - ∑ a, B₀ j a * B₀ l a = Δ j l)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∫ q, interpD (interpG (sOrth lam (-(s • ones (m + 1)))) B₁ B₀) 0 B₁ B₀ t q ∂(P2k m)| ≤ Bd) :
    |retainedFitCDF ν c y s - gaussianMaxCDF A s -
        ((∑ j, ∑ l, Δ j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2 +
          corrSum (keepColumns c y) (edgeCJd ν d y s) k)| ≤
      exactErr2 ν d y s S k A' Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c y),
          (standardArray (m + 1)).real {g | s < correlatedObservation A' g j}) + Bd / 2 := by
  have h1 := retained_exact_d2 ν d y s S k A' Elift c hS hn hD hs hσ hA' hdiag hlift
  have h2 := mask_gap A' (keepColumns c y) s
  have h3 := gaussMax_cov_second A' A B₁ B₀ Δ hl hcov₁ hcov₀ hΔ s hB
  set R := retainedFitCDF ν c y s
  set Mk := maskCDF (standardArray (m + 1)) (keepColumns c y) (correlatedObservation A') s
  set G' := gaussianMaxCDF A' s
  set G := gaussianMaxCDF A s
  set H := (∑ j, ∑ l, Δ j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2
  set Cs := corrSum (keepColumns c y) (edgeCJd ν d y s) k
  have e : R - G - (H + Cs) = (R - Mk - Cs) + (Mk - G') + (G' - G - H) := by ring
  rw [e]
  refine (abs_add _ _).trans ?_
  refine (add_le_add_right (abs_add _ _) _).trans ?_
  linarith

variable {m : ℕ}

/-- **Inner comparison at full dimension, order-`d` baseline.** -/
theorem inner_shifted_d2 (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (m + 1)) (s t : ℝ)
    (S : Finset (Fin (m + 1))) (k : ℕ) (A A' B₀ B₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {lam Bd L K R : ℝ} (hl : 0 < lam) (hK : 0 ≤ K) (Elift : Finset (Fin (m + 1)) → ℝ)
    (c : ℝ) (hS : S = keepColumns c y) (hn : 0 < n)
    (hDv : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤ Elift J)
    (hcov₀ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * B₀ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hcov₁ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A' j l) ^ 2 =
      ∑ l, (∑ j, r j * B₁ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hΔ : ∀ j l, ∑ a, B₁ j a * B₁ l a - ∑ a, B₀ j a * B₀ l a = Δ s j l)
    (hB : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      |∫ q, interpD (interpG (sOrth lam (-(s • ones (m + 1)))) B₁ B₀) 0 B₁ B₀ θ q ∂(P2k m)| ≤ Bd)
    (hD : DensityLip lam B₀ t K R) (hf : 0 < gt lam B₀ t)
    (hR : |s - t| + |innerCd ν d y c lam k B₀ Δ t| / gt lam B₀ t ≤ R)
    (hC : |innerCd ν d y c lam k B₀ Δ s - innerCd ν d y c lam k B₀ Δ t| ≤ L * |s - t|) :
    |retainedFitCDF ν c y s -
        gaussianMaxCDF A (s + innerCd ν d y c lam k B₀ Δ t / gt lam B₀ t)| ≤
      (exactErr2 ν d y s S k A' Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c y),
          (standardArray (m + 1)).real {g | s < correlatedObservation A' g j}) + Bd / 2) +
      L * |s - t| +
      K * (|s - t| + |innerCd ν d y c lam k B₀ Δ t| / gt lam B₀ t) *
        (|innerCd ν d y c lam k B₀ Δ t| / gt lam B₀ t) :=
  shift_of_expansion A B₀ hl hcov₀ hK hD (innerCd ν d y c lam k B₀ Δ) hf s _ hR
    (retained_full_d2 ν d y s S k A A' B₀ B₁ (Δ s) hl Elift c hS hn hDv hs hσ hA' hdiag hlift hcov₀
      hcov₁ hΔ hB) hC

/-- **Retained fitted CDF at the linearized shift.** Chains `inner_shifted` (at the resampled
rows), `inner_lin` and `retained_of_inner`: the retained fitted CDF at `s` is the base Gaussian
max CDF at `s + h(w)`, `h(w) = h₀ + liftSum 0 β w`, up to the inner error plus
`(g + K R) · innerLinW`. -/
theorem retained_lin_d2 (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (w : Vec n) (s t : ℝ)
    (k : ℕ) (A A' B₀ B₁ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {lam Bd L K R : ℝ} (hl : 0 < lam) (hK : 0 ≤ K) (Elift : Finset (Fin (m + 1)) → ℝ)
    (c κE κH : ℝ) (hn : 0 < n)
    (hDv : ∀ j, 0 < ∑ i, dev (resample x w) i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν (resample x w) s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ keepColumns c (resample x w) → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA (resample x w) (enumJ J))
          (liftR (resample x w) (enumJ J) s) ⁻¹' SelfNormalized.GaussianOrthant.orthant
            (fun _ => s)) - edgeWd ν d (resample x w) s J| ≤ Elift J)
    (hcov₀ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * B₀ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hcov₁ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A' j l) ^ 2 =
      ∑ l, (∑ j, r j * B₁ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hΔs : ∀ j l, ∑ a, B₁ j a * B₁ l a - ∑ a, B₀ j a * B₀ l a = Δ s j l)
    (hΔt : ∀ j l, Δ t j l = liftCovG ν (resample x w) t j l - ∑ a, A j a * A l a)
    (hB : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      |∫ q, interpD (interpG (sOrth lam (-(s • ones (m + 1)))) B₁ B₀) 0 B₁ B₀ θ q ∂(P2k m)| ≤ Bd)
    (hD : DensityLip lam B₀ t K R) (hf : 0 < gt lam B₀ t)
    (hR : |s - t| + |innerCd ν d (resample x w) c lam k B₀ Δ t| / gt lam B₀ t ≤ R)
    (hC : |innerCd ν d (resample x w) c lam k B₀ Δ s - innerCd ν d (resample x w) c lam k B₀ Δ t| ≤
      L * |s - t|)
    (hQ : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2)
    (h1 : |s + innerCd ν d (resample x w) c lam k B₀ Δ t / gt lam B₀ t - t| ≤ R)
    (h2 : |s + (linH0d ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
        liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) - t| ≤ R) :
    |retainedFitCDF ν c (resample x w) s -
        gaussianMaxCDF A (s + (linH0d ν x (fun j l => ∑ a, A j a * A l a)
          (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w))| ≤
      ((exactErr2 ν d (resample x w) s (keepColumns c (resample x w)) k A' Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c (resample x w)),
          (standardArray (m + 1)).real {g | s < correlatedObservation A' g j}) + Bd / 2) +
      L * |s - t| +
      K * (|s - t| + |innerCd ν d (resample x w) c lam k B₀ Δ t| / gt lam B₀ t) *
        (|innerCd ν d (resample x w) c lam k B₀ Δ t| / gt lam B₀ t)) +
      (|gt lam B₀ t| + K * R) * innerLinWd ν d x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
        (gt lam B₀ t) w := by
  have hin := inner_shifted_d2 ν d (resample x w) s t (keepColumns c (resample x w)) k A A' B₀ B₁ Δ
    hl hK Elift c rfl hn hDv hs hσ hA' hdiag hlift hcov₀ hcov₁ hΔs hB hD hf hR hC
  have hlin := inner_lin_d ν d x c lam t k B₀ (fun j l => ∑ a, A j a * A l a) κX κY Δ κE κH
    (gt lam B₀ t) hf w hΔt hn hQ he
  exact retained_of_inner A B₀ hl hcov₀ hK hD hin hlin h1 h2

end Section811
end OrdinaryWildThreeHalves
