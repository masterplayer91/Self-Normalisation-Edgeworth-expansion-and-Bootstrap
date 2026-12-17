/-
  (W3) with the order-`d` baseline: the inner correction `innerCd` (covariance + cubic + higher
  order) linearized in the multipliers. The higher-order sieve is centred at a free constant `κH`
  (as the cubic part is centred at `κE`); its width `|corrSum highCJ − κH|` joins `innerLinWd`.
-/
import SelfNormalized.Section812ExactD
import SelfNormalized.Section812W3Lin

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

theorem corrSum_add {p : ℕ} (S : Finset (Fin p)) (C₁ C₂ : Finset (Fin p) → ℝ) (k : ℕ) :
    corrSum S (fun J => C₁ J + C₂ J) k = corrSum S C₁ k + corrSum S C₂ k := by
  unfold corrSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs <;> simp

/-- The centre of the order-`d` inner shift. -/
def linH0d (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1))
    (R H κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH g : ℝ) : ℝ :=
  (w3H0 ν x R H κX κY + κE + κH) / g

/-- The width of the order-`d` inner linearization. -/
def innerLinWd (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (c t : ℝ) (k : ℕ)
    (H κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH g : ℝ) (w : Vec n) : ℝ :=
  innerLinW ν x c t k H κX κY κE g w +
    |corrSum (keepColumns c (resample x w)) (highCJ ν d (resample x w) t) k - κH| / g

/-- **(W3), order `d`: linearization of the inner correction.** -/
theorem inner_lin_d (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (c lam t : ℝ) (k : ℕ)
    (B₀ R κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH g : ℝ) (hg : 0 < g) (w : Vec n)
    (hΔ : ∀ j l, Δ t j l = liftCovG ν (resample x w) t j l - R j l)
    (hn : 0 < n) (hQ : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2) :
    |innerCd ν d (resample x w) c lam k B₀ Δ t / g -
        (linH0d ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH g +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) w)| ≤
      innerLinWd ν d x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH g w := by
  have h1 := inner_lin ν x c lam t k B₀ R κX κY Δ κE g hg w hΔ hn hQ he
  set S := keepColumns c (resample x w)
  set Hs := corrSum S (highCJ ν d (resample x w) t) k
  have hsplit : innerCd ν d (resample x w) c lam k B₀ Δ t =
      innerC ν (resample x w) c lam k B₀ Δ t + Hs := by
    unfold innerCd innerC edgeCJd
    rw [corrSum_add]; ring
  have hH : linH0d ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH g =
      linH0 ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g + κH / g := by
    unfold linH0d linH0; ring
  rw [hsplit, hH, innerLinWd]
  have e : (innerC ν (resample x w) c lam k B₀ Δ t + Hs) / g -
      (linH0 ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g + κH / g +
        liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) w) =
      (innerC ν (resample x w) c lam k B₀ Δ t / g -
        (linH0 ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) w)) + (Hs - κH) / g := by
    field_simp; ring
  rw [e]
  refine (abs_add _ _).trans (add_le_add h1 ?_)
  rw [abs_div, abs_of_pos hg]

/-- **Retained fitted CDF at the linearized shift.** Chains `inner_shifted` (at the resampled
rows), `inner_lin` and `retained_of_inner`: the retained fitted CDF at `s` is the base Gaussian
max CDF at `s + h(w)`, `h(w) = h₀ + liftSum 0 β w`, up to the inner error plus
`(g + K R) · innerLinW`. -/
theorem retained_lin_d (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (w : Vec n) (s t : ℝ)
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
      ((exactErrD ν d (resample x w) s (keepColumns c (resample x w)) k A' Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c (resample x w)),
          (standardArray (m + 1)).real {g | s < correlatedObservation A' g j}) + Bd / 2) +
      L * |s - t| +
      K * (|s - t| + |innerCd ν d (resample x w) c lam k B₀ Δ t| / gt lam B₀ t) *
        (|innerCd ν d (resample x w) c lam k B₀ Δ t| / gt lam B₀ t)) +
      (|gt lam B₀ t| + K * R) * innerLinWd ν d x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
        (gt lam B₀ t) w := by
  have hin := inner_shifted_d ν d (resample x w) s t (keepColumns c (resample x w)) k A A' B₀ B₁ Δ
    hl hK Elift c rfl hn hDv hs hσ hA' hdiag hlift hcov₀ hcov₁ hΔs hB hD hf hR hC
  have hlin := inner_lin_d ν d x c lam t k B₀ (fun j l => ∑ a, A j a * A l a) κX κY Δ κE κH
    (gt lam B₀ t) hf w hΔt hn hQ he
  exact retained_of_inner A B₀ hl hcov₀ hK hD hin hlin h1 h2

end Section811
end OrdinaryWildThreeHalves
