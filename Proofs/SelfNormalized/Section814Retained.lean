/-
  Discharging the `retained` field of the inner ingredients through `retained_lin_d2`:
  `RetainedLinHyp` bundles the hypotheses of `retained_lin_d2` at one outer weight `w` and
  threshold `s` (the lift bound per intersection `hlift`, the covariance factors, and the named
  W1-type inputs `hB`, `hD`, `hC`); `RetainedLinHyp.err` is its error; `retained_of_lin` gives the
  `retained` field with `h₀ = linH0d …`, `α = 0`, `β = linBeta …` once `err ≤ E₁ w`.
-/
import SelfNormalized.Section812StripChain
import SelfNormalized.Section814Thm42
import SelfNormalized.Section813Assembly

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- Hypotheses of `retained_lin_d2` at one `(w, s)`. -/
structure RetainedLinHyp (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (w : Vec n)
    (s t : ℝ) (k : ℕ) (A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam c κE κH : ℝ) where
  A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  B₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  Bd : ℝ
  L : ℝ
  K : ℝ
  R : ℝ
  Elift : Finset (Fin (m + 1)) → ℝ
  hl : 0 < lam
  hK : 0 ≤ K
  hn : 0 < n
  hDv : ∀ j, 0 < ∑ i, dev (resample x w) i j ^ 2
  hs : 0 ≤ s
  hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2
  hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν (resample x w) s j l
  hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0
  hlift : ∀ J, J ⊆ keepColumns c (resample x w) → J.card ≤ k + 1 → |(sample ν n).real (liftVec (liftA (resample x w) (enumJ J)) (liftR (resample x w) (enumJ J) s) ⁻¹' SelfNormalized.GaussianOrthant.orthant (fun _ => s)) - edgeWd ν d (resample x w) s J| ≤ Elift J
  hcov₀ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 = ∑ l, (∑ j, r j * B₀ j l) ^ 2 + lam * ∑ j, r j ^ 2
  hcov₁ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A' j l) ^ 2 = ∑ l, (∑ j, r j * B₁ j l) ^ 2 + lam * ∑ j, r j ^ 2
  hΔs : ∀ j l, ∑ a, B₁ j a * B₁ l a - ∑ a, B₀ j a * B₀ l a = Δ s j l
  hΔt : ∀ j l, Δ t j l = liftCovG ν (resample x w) t j l - ∑ a, A j a * A l a
  hB : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |∫ q, interpD (interpG (sOrth lam (-(s • ones (m + 1)))) B₁ B₀) 0 B₁ B₀ θ q ∂(P2k m)| ≤ Bd
  hD : DensityLip lam B₀ t K R
  hf : 0 < gt lam B₀ t
  hR : |s - t| + |innerCd ν d (resample x w) c lam k B₀ Δ t| / gt lam B₀ t ≤ R
  hC : |innerCd ν d (resample x w) c lam k B₀ Δ s - innerCd ν d (resample x w) c lam k B₀ Δ t| ≤ L * |s - t|
  hQ : ∀ j, 0 < Q0 x j j
  he : ∀ j, |eW x w j j| ≤ 1 / 2
  h1 : |s + innerCd ν d (resample x w) c lam k B₀ Δ t / gt lam B₀ t - t| ≤ R
  h2 : |s + (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) + liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) - t| ≤ R

/-- The error of `retained_lin_d2`. -/
def RetainedLinHyp.err {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {w : Vec n}
    {s t : ℝ} {k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam c κE κH : ℝ}
    (H : RetainedLinHyp ν d x w s t k A B₀ κX κY lam c κE κH) : ℝ :=
  ((exactErr2 ν d (resample x w) s (keepColumns c (resample x w)) k H.A' H.Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c (resample x w)),
          (standardArray (m + 1)).real {g | s < correlatedObservation H.A' g j}) + H.Bd / 2) +
      H.L * |s - t| +
      H.K * (|s - t| + |innerCd ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t) *
        (|innerCd ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t)) +
      (|gt lam B₀ t| + H.K * H.R) * innerLinWd ν d x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
        (gt lam B₀ t) w

theorem RetainedLinHyp.bound {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {w : Vec n}
    {s t : ℝ} {k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam c κE κH : ℝ}
    (H : RetainedLinHyp ν d x w s t k A B₀ κX κY lam c κE κH) :
    |retainedFitCDF ν c (resample x w) s -
        gaussianMaxCDF A (s + (linH0d ν x (fun j l => ∑ a, A j a * A l a)
          (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w))| ≤ H.err :=
  retained_lin_d2 ν d x w s t k A H.A' B₀ H.B₁ κX κY H.Δ H.hl H.hK H.Elift c κE κH H.hn H.hDv H.hs
    H.hσ H.hA' H.hdiag H.hlift H.hcov₀ H.hcov₁ H.hΔs H.hΔt H.hB H.hD H.hf H.hR H.hC H.hQ H.he H.h1 H.h2

/-- **The `retained` field from `retained_lin_d2`.** -/
theorem retained_of_lin (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (t : ℝ) (k : ℕ)
    (A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam c κE κH : ℝ) (bad : Set (Vec n))
    (E₁ : Vec n → ℝ) (pts : Vec n → Set ℝ)
    (hyp : ∀ w ∉ bad, ∀ s ∈ pts w, ∃ H : RetainedLinHyp ν d x w s t k A B₀ κX κY lam c κE κH,
      H.err ≤ E₁ w) :
    ∀ w ∉ bad, ∀ s ∈ pts w,
      |retainedFitCDF ν c (resample x w) s -
        gaussianMaxCDF A (s + (linH0d ν x (fun j l => ∑ a, A j a * A l a)
          (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w))| ≤ E₁ w :=
  fun w hw s hs => by
    obtain ⟨H, hH⟩ := hyp w hw s hs
    exact H.bound.trans hH

/-- The inner ingredients with the `retained` field replaced by `retained_lin_d2` data:
`h₀ = linH0d …`, `α = 0`, `β = linBeta …`. -/
structure InnerLinData {n m : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (b v : ℝ) where
  A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  lam : ℝ
  hl : 0 < lam
  hcov : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
    ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2
  t : ℝ
  c : ℝ
  f₀ : ℝ
  K : ℝ
  R : ℝ
  L : ℝ
  Em : ℝ
  Edel : ℝ
  S : Finset (Fin (m + 1))
  E₁ : Vec n → ℝ
  E₂ : Vec n → ℝ
  bad : Set (Vec n)
  C : ℝ → ℝ
  hK : 0 ≤ K
  hD : DensityLip lam Bm t K R
  hf : 0 < f₀
  hGt : gaussianMaxCDF A t = b
  hE : ∀ w ∉ bad, 0 < E₁ w + E₂ w
  slopeR : ∀ w ∉ bad, gaussianMaxCDF A t + f₀ * (2 * (E₁ w + E₂ w) / f₀) ≤
    gaussianMaxCDF A (t + 2 * (E₁ w + E₂ w) / f₀)
  slopeL : ∀ w ∉ bad, gaussianMaxCDF A (t - 2 * (E₁ w + E₂ w) / f₀) ≤
    gaussianMaxCDF A t - f₀ * (2 * (E₁ w + E₂ w) / f₀)
  d : ℕ
  k : ℕ
  κX : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  κE : ℝ
  κH : ℝ
  hR : |(linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))| ≤ R
  retained : ∀ w ∉ bad, ∀ s ∈ ({t - ((linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) + 2 * (E₁ w + E₂ w) / f₀,
      t - ((linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) - 2 * (E₁ w + E₂ w) / f₀} : Set ℝ),
    ∃ H : RetainedLinHyp ν d x w s t k A Bm κX κY lam c κE κH, H.err ≤ E₁ w
  deletion : ∀ w ∉ bad, ∀ s ∈ ({t - ((linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) + 2 * (E₁ w + E₂ w) / f₀,
      t - ((linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) - 2 * (E₁ w + E₂ w) / f₀} : Set ℝ),
    |retainedFitCDF ν c (resample x w) s - fitCDF ν (resample x w) s| ≤ E₂ w
  hfull : |maskCDF (sample ν n) S (movedCols x (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t))) (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) - gaussianMaxCDF A (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) -
    C (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)))| ≤ Em
  hdel : ∑ j ∈ univ.filter (fun j => j ∉ S),
      (sample ν n).real {w | t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) < movedCols x (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w j} ≤ Edel
  hC : |C (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) - C t| ≤ L * |(linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))|
  crossing : (Em + Edel + K * (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) ^ 2 + L * |(linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))|) + (sample ν n).real bad +
    (sample ν n).real {w | |score (resample x w) + ((linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) - t| ≤
      2 * (2 * E₁ w / f₀)} +
    (sample ν n).real {w | |score (resample x w) + ((linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) - t| ≤
      2 * (2 * E₂ w / f₀)} ≤ v

/-- **`InnerLinData` gives the inner ingredients** (the `retained` field via `retained_lin_d2`). -/
def InnerLinData.toIngredients {n m : ℕ} {ν : ProbabilityMeasure ℝ} {x : Rows n (m + 1)} {b v : ℝ}
    (D : InnerLinData ν x b v) : InnerIngredients ν x b v where
  A := D.A
  Bm := D.Bm
  lam := D.lam
  hl := D.hl
  hcov := D.hcov
  t := D.t
  c := D.c
  f₀ := D.f₀
  h₀ := linH0d ν x (fun j l => ∑ a, D.A j a * D.A l a) (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) D.κX D.κY D.κE D.κH (gt D.lam D.Bm D.t)
  K := D.K
  R := D.R
  L := D.L
  Em := D.Em
  Edel := D.Edel
  α := 0
  β := linBeta x (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) (gt D.lam D.Bm D.t)
  S := D.S
  E₁ := D.E₁
  E₂ := D.E₂
  bad := D.bad
  C := D.C
  hK := D.hK
  hD := D.hD
  hR := D.hR
  hf := D.hf
  hGt := D.hGt
  hE := D.hE
  slopeR := D.slopeR
  slopeL := D.slopeL
  retained := retained_of_lin ν D.d x D.t D.k D.A D.Bm D.κX D.κY D.lam D.c D.κE D.κH D.bad D.E₁ _ D.retained
  deletion := D.deletion
  hfull := D.hfull
  hdel := D.hdel
  hC := D.hC
  crossing := D.crossing

end Section811
end OrdinaryWildThreeHalves
