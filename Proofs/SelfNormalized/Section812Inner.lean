/-
  §8.12, the inner comparison at full dimension: the retained fitted CDF at `s` equals the base
  Gaussian max CDF at the shifted point `s + C(t)/g(t)`, where `C` collects the covariance
  correction `½ Σ Δ H̄` and the cubic corrections (`inner_shifted`).
-/
import SelfNormalized.Section812Exact
import SelfNormalized.Section812Assemble

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- **Shift from an expansion.** If `Rs = G_A(s) + C(s) + O(Ea)`, `C` is `L`-Lipschitz at `t` and
the Gaussian max density is `K`-Lipschitz near `t`, then `Rs = G_A(s + C(t)/g(t))` up to
`Ea + L|s-t| + K(|s-t| + |C(t)|/g(t))|C(t)|/g(t)`. -/
theorem shift_of_expansion {p : ℕ} (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t Ea L K R : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm t K R) (C : ℝ → ℝ) (hf : 0 < gt lam Bm t) (s Rs : ℝ)
    (hR : |s - t| + |C t| / gt lam Bm t ≤ R)
    (ha : |Rs - gaussianMaxCDF A s - C s| ≤ Ea) (hC : |C s - C t| ≤ L * |s - t|) :
    |Rs - gaussianMaxCDF A (s + C t / gt lam Bm t)| ≤
      Ea + L * |s - t| + K * (|s - t| + |C t| / gt lam Bm t) * (|C t| / gt lam Bm t) := by
  have hh : |C t / gt lam Bm t| = |C t| / gt lam Bm t := by rw [abs_div, abs_of_pos hf]
  have ht := shift_taylor_loc hK (Gt_hasDeriv hl Bm) hD s (C t / gt lam Bm t) (by rw [hh]; exact hR)
  rw [hh] at ht
  rw [gaussMax_eq_Gt A Bm hl hcov]
  rw [gaussMax_eq_Gt A Bm hl hcov] at ha
  have e : C t / gt lam Bm t * gt lam Bm t = C t := by field_simp
  rw [e] at ht
  calc |Rs - Gt lam Bm (s + C t / gt lam Bm t)|
      = |(Rs - Gt lam Bm s - C s) + (C s - C t) -
          (Gt lam Bm (s + C t / gt lam Bm t) - Gt lam Bm s - C t)| := by ring_nf
    _ ≤ |Rs - Gt lam Bm s - C s| + |C s - C t| +
          |Gt lam Bm (s + C t / gt lam Bm t) - Gt lam Bm s - C t| :=
        (abs_sub _ _).trans (add_le_add_right (abs_add _ _) _)
    _ ≤ _ := by gcongr

variable {n m : ℕ}

/-- The full first-order correction at threshold `s`: covariance term plus cubic terms. -/
def innerC (ν : ProbabilityMeasure ℝ) (y : Rows n (m + 1)) (c lam : ℝ) (k : ℕ)
    (B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (s : ℝ) : ℝ :=
  (∑ j, ∑ l, Δ s j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2 +
    corrSum (keepColumns c y) (edgeCJ ν y s) k

/-- **Inner comparison at full dimension.** -/
theorem inner_shifted (ν : ProbabilityMeasure ℝ) (y : Rows n (m + 1)) (s t : ℝ)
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
          orthant (fun _ => s)) - edgeW ν y s J| ≤ Elift J)
    (hcov₀ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * B₀ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hcov₁ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A' j l) ^ 2 =
      ∑ l, (∑ j, r j * B₁ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hΔ : ∀ j l, ∑ a, B₁ j a * B₁ l a - ∑ a, B₀ j a * B₀ l a = Δ s j l)
    (hB : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      |∫ q, interpD (interpG (sOrth lam (-(s • ones (m + 1)))) B₁ B₀) 0 B₁ B₀ θ q ∂(P2k m)| ≤ Bd)
    (hD : DensityLip lam B₀ t K R) (hf : 0 < gt lam B₀ t)
    (hR : |s - t| + |innerC ν y c lam k B₀ Δ t| / gt lam B₀ t ≤ R)
    (hC : |innerC ν y c lam k B₀ Δ s - innerC ν y c lam k B₀ Δ t| ≤ L * |s - t|) :
    |retainedFitCDF ν c y s -
        gaussianMaxCDF A (s + innerC ν y c lam k B₀ Δ t / gt lam B₀ t)| ≤
      (exactErr ν y s S k A' Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c y),
          (standardArray (m + 1)).real {g | s < correlatedObservation A' g j}) + Bd / 2) +
      L * |s - t| +
      K * (|s - t| + |innerC ν y c lam k B₀ Δ t| / gt lam B₀ t) *
        (|innerC ν y c lam k B₀ Δ t| / gt lam B₀ t) :=
  shift_of_expansion A B₀ hl hcov₀ hK hD (innerC ν y c lam k B₀ Δ) hf s _ hR
    (retained_full ν y s S k A A' B₀ B₁ (Δ s) hl Elift c hS hn hDv hs hσ hA' hdiag hlift hcov₀
      hcov₁ hΔ hB) hC

end Section811
end OrdinaryWildThreeHalves
