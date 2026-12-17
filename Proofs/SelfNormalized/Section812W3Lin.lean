/-
  (W3), step 5: the full linearization of the inner correction in the multipliers.
  `innerC(resample x w, t) / g(t) = h₀ + liftSum 0 β w` up to
  `(covLin + edgeTail + |edgeFull - κE|) / g(t)` (`inner_lin`): the covariance part is
  linearized by `w3_cov`, the cubic sieve is replaced by its full-dimension value by
  `corrSum_edge`, and the full-dimension cubic correction is centred at a constant `κE`.
-/
import SelfNormalized.Section812W3Edge
import SelfNormalized.Section812Inner

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- The centre of the inner shift. -/
def linH0 (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (R H κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (κE g : ℝ) : ℝ :=
  (w3H0 ν x R H κX κY + κE) / g

/-- The quadratic coefficients of the inner shift. -/
def linBeta (x : Rows n (m + 1)) (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (g : ℝ) : Vec n :=
  fun i => w3Beta x H i / g

/-- The width of the inner linearization. -/
def innerLinW (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (c t : ℝ) (k : ℕ)
    (H κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE g : ℝ) (w : Vec n) : ℝ :=
  (covLin ν x t H κX κY w + edgeTail ν (resample x w) t (keepColumns c (resample x w)) k +
    |edgeFull ν (resample x w) t (keepColumns c (resample x w)) - κE|) / g

/-- **(W3): linearization of the inner correction.** -/
theorem inner_lin (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (c lam t : ℝ) (k : ℕ)
    (B₀ R κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE g : ℝ) (hg : 0 < g) (w : Vec n)
    (hΔ : ∀ j l, Δ t j l = liftCovG ν (resample x w) t j l - R j l)
    (hn : 0 < n) (hQ : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2) :
    |innerC ν (resample x w) c lam k B₀ Δ t / g -
        (linH0 ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) w)| ≤
      innerLinW ν x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g w := by
  set H := hessE lam (-(t • ones (m + 1))) B₀
  set S := keepColumns c (resample x w)
  have hcov := w3_cov ν x t R H κX κY w hn hQ he
  have hedge := corrSum_edge ν (resample x w) t S k
  have hC : innerC ν (resample x w) c lam k B₀ Δ t =
      covPart ν x t R H w + corrSum S (edgeCJ ν (resample x w) t) k := by
    unfold innerC covPart
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hΔ]; ring
  have hL : liftSum 0 (linBeta x H g) w = (∑ i, w3Beta x H i * (w i ^ 2 - 1)) / g := by
    unfold liftSum linBeta
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply, zero_mul, zero_add]; ring
  rw [hC, hL, linH0, innerLinW, ← add_div, ← sub_div, abs_div, abs_of_pos hg]
  refine div_le_div_of_nonneg_right ?_ hg.le
  calc |covPart ν x t R H w + corrSum S (edgeCJ ν (resample x w) t) k -
        (w3H0 ν x R H κX κY + κE + ∑ i, w3Beta x H i * (w i ^ 2 - 1))|
      = |(covPart ν x t R H w - (w3H0 ν x R H κX κY + ∑ i, w3Beta x H i * (w i ^ 2 - 1))) +
          (corrSum S (edgeCJ ν (resample x w) t) k - edgeFull ν (resample x w) t S) +
          (edgeFull ν (resample x w) t S - κE)| := by ring_nf
    _ ≤ _ := by
      refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add hcov hedge)) le_rfl)

/-- **Retained fitted CDF at the linearized shift.** Chains `inner_shifted` (at the resampled
rows), `inner_lin` and `retained_of_inner`: the retained fitted CDF at `s` is the base Gaussian
max CDF at `s + h(w)`, `h(w) = h₀ + liftSum 0 β w`, up to the inner error plus
`(g + K R) · innerLinW`. -/
theorem retained_lin (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (w : Vec n) (s t : ℝ)
    (k : ℕ) (A A' B₀ B₁ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {lam Bd L K R : ℝ} (hl : 0 < lam) (hK : 0 ≤ K) (Elift : Finset (Fin (m + 1)) → ℝ)
    (c κE : ℝ) (hn : 0 < n)
    (hDv : ∀ j, 0 < ∑ i, dev (resample x w) i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν (resample x w) s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ keepColumns c (resample x w) → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA (resample x w) (enumJ J))
          (liftR (resample x w) (enumJ J) s) ⁻¹' SelfNormalized.GaussianOrthant.orthant
            (fun _ => s)) - edgeW ν (resample x w) s J| ≤ Elift J)
    (hcov₀ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * B₀ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hcov₁ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A' j l) ^ 2 =
      ∑ l, (∑ j, r j * B₁ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hΔs : ∀ j l, ∑ a, B₁ j a * B₁ l a - ∑ a, B₀ j a * B₀ l a = Δ s j l)
    (hΔt : ∀ j l, Δ t j l = liftCovG ν (resample x w) t j l - ∑ a, A j a * A l a)
    (hB : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      |∫ q, interpD (interpG (sOrth lam (-(s • ones (m + 1)))) B₁ B₀) 0 B₁ B₀ θ q ∂(P2k m)| ≤ Bd)
    (hD : DensityLip lam B₀ t K R) (hf : 0 < gt lam B₀ t)
    (hR : |s - t| + |innerC ν (resample x w) c lam k B₀ Δ t| / gt lam B₀ t ≤ R)
    (hC : |innerC ν (resample x w) c lam k B₀ Δ s - innerC ν (resample x w) c lam k B₀ Δ t| ≤
      L * |s - t|)
    (hQ : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2)
    (h1 : |s + innerC ν (resample x w) c lam k B₀ Δ t / gt lam B₀ t - t| ≤ R)
    (h2 : |s + (linH0 ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE (gt lam B₀ t) +
        liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) - t| ≤ R) :
    |retainedFitCDF ν c (resample x w) s -
        gaussianMaxCDF A (s + (linH0 ν x (fun j l => ∑ a, A j a * A l a)
          (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE (gt lam B₀ t) +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w))| ≤
      ((exactErr ν (resample x w) s (keepColumns c (resample x w)) k A' Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c (resample x w)),
          (standardArray (m + 1)).real {g | s < correlatedObservation A' g j}) + Bd / 2) +
      L * |s - t| +
      K * (|s - t| + |innerC ν (resample x w) c lam k B₀ Δ t| / gt lam B₀ t) *
        (|innerC ν (resample x w) c lam k B₀ Δ t| / gt lam B₀ t)) +
      (|gt lam B₀ t| + K * R) * innerLinW ν x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE
        (gt lam B₀ t) w := by
  have hin := inner_shifted ν (resample x w) s t (keepColumns c (resample x w)) k A A' B₀ B₁ Δ
    hl hK Elift c rfl hn hDv hs hσ hA' hdiag hlift hcov₀ hcov₁ hΔs hB hD hf hR hC
  have hlin := inner_lin ν x c lam t k B₀ (fun j l => ∑ a, A j a * A l a) κX κY Δ κE
    (gt lam B₀ t) hf w hΔt hn hQ he
  exact retained_of_inner A B₀ hl hcov₀ hK hD hin hlin h1 h2

end Section811
end OrdinaryWildThreeHalves
