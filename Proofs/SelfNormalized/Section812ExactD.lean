/-
  §8.12 with the order-`d` Edgeworth baseline: the retained fitted CDF against the lifted-covariance
  Gaussian plus the cubic *and* higher-order (`highCJ`) corrections. Same sieve as
  `Section812Exact`, with `edgeW` replaced by the order-`d` weight `edgeWd`.
-/
import SelfNormalized.Section812OrderD
import SelfNormalized.Section812Inner

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- `column_edge` for an arbitrary reference weight `W`. -/
theorem column_edge_gen (ν : ProbabilityMeasure ℝ) (y : Rows n p) (S J : Finset (Fin p))
    (hJ : J ⊆ S) (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) {s : ℝ} (hs : 0 ≤ s)
    {Elift W : ℝ}
    (hlift : |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
        orthant (fun _ => s)) - W| ≤ Elift) :
    |maskMass (sample ν n) S (fun w : Vec n => fun j => column (resample y w) j) J s - W| ≤
      (sample ν n).real {w | ∃ j ∈ Finset.univ.image (enumJ J),
        |linStat y (natScale y) w j - s * (1 + quadDev y (natScale y) w j / 2)| ≤
          s * quadDev y (natScale y) w j ^ 2 / 2} + Elift := by
  have hcol := column_orthant_lift ν y (enumJ J) hn hD hs
  have hm : maskMass (sample ν n) S (fun w : Vec n => fun j => column (resample y w) j) J s =
      (sample ν n).real {w | ∀ l, s < column (resample y w) (enumJ J l)} := by
    unfold maskMass; rw [if_pos hJ, exceed_enum]
  rw [hm]
  exact (abs_sub_le _ _ _).trans (add_le_add hcol hlift)

/-- The order-`d` integral splits as the first-order integral plus `highCorr`. -/
theorem edgeρd_split (ν : ProbabilityMeasure ℝ) (d : ℕ) {k n : ℕ} (A R : Fin k → Vec n)
    (t : Fin k → ℝ) :
    ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρd ν d x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρ ν x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) +
        highCorr ν d A R t := by
  rw [edge_split_d, edge_split]

/-- The order-`d` lifted Edgeworth weight of an intersection. -/
def edgeWd (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ) (J : Finset (Fin p)) : ℝ :=
  ∫ x in gaussVec ν (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹' orthant (fun _ => s),
    edgeρd ν d x ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))

/-- The higher-order correction of an intersection. -/
def highCJ (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ) (J : Finset (Fin p)) : ℝ :=
  highCorr ν d (liftA y (enumJ J)) (liftR y (enumJ J) s) (fun _ => s)

/-- The full order-`d` correction of an intersection: cubic plus higher order. -/
def edgeCJd (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ) (J : Finset (Fin p)) : ℝ :=
  edgeCJ ν y s J + highCJ ν d y s J

def liftErrD (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p))
    (Elift : Finset (Fin p) → ℝ) (J : Finset (Fin p)) : ℝ :=
  if J ⊆ S then |stripE ν y s J| + |Elift J| else 0

/-- The total error of the retained sieve against the order-`d` baseline. -/
def exactErrD (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p))
    (k : ℕ) (A' : Matrix (Fin p) (Fin p) ℝ) (Elift : Finset (Fin p) → ℝ) : ℝ :=
  2 * (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      liftErrD ν y s S Elift J) +
    (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), |edgeCJd ν d y s J|) +
    2 * levelF (fun J => maskMass (standardArray p) S (correlatedObservation A') J s) (k + 1)

/-- **Retained fitted CDF against the order-`d` baseline.** -/
theorem retained_exact_d (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ)
    (S : Finset (Fin p)) (k : ℕ) (A' : Matrix (Fin p) (Fin p) ℝ) (Elift : Finset (Fin p) → ℝ)
    (c : ℝ) (hS : S = keepColumns c y) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤ Elift J) :
    |retainedFitCDF ν c y s -
        maskCDF (standardArray p) (keepColumns c y) (correlatedObservation A') s -
        corrSum (keepColumns c y) (edgeCJd ν d y s) k| ≤ exactErrD ν d y s S k A' Elift := by
  classical
  set CE := edgeCJd ν d y s
  set eE := liftErrD ν y s S Elift
  unfold exactErrD
  rw [← hS]
  set F : Finset (Fin p) → ℝ := fun J => if J ⊆ S then edgeWd ν d y s J else 0
  set M := fun J => maskMass (standardArray p) S (correlatedObservation A') J s
  have hdec : ∀ J, J ⊆ S → J.card ≤ k + 1 → |F J - M J - CE J| ≤ 0 := fun J hJ _ => by
    simp only [F, M, hJ, if_true]
    rw [mask_gauss_enum A' S J hJ s, edgeWd, edgeρd_split,
      exact_weight ν A' (enumJ J) _ _ hσ (fun j l => (hA' _ _).trans (liftCov_enum ν y s _ j l).symm)
        (fun l => hdiag _) s]
    simp only [CE, edgeCJd, edgeCJ, highCJ]; rw [abs_nonpos_iff]; ring
  have herr : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (sample ν n) S (fun w : Vec n => fun j => column (resample y w) j) J s - F J| ≤
        eE J := fun J hJ hc => by
    simp only [F, eE, liftErrD, hJ, if_true]
    refine (column_edge_gen ν y S J hJ hn hD hs (hlift J hJ hc)).trans ?_
    exact add_le_add (le_abs_self _) (le_abs_self _)
  have htop : ∀ J, J.card = k + 1 → J ⊆ S → |F J - M J| ≤ |CE J| := fun J hc hJ => by
    have := hdec J hJ hc.le
    have h0 : F J - M J - CE J = 0 := abs_nonpos_iff.1 this
    rw [show F J - M J = CE J by linarith]
  have he : ∀ J, 0 ≤ eE J := fun J => by
    simp only [eE, liftErrD]; split_ifs <;> positivity
  have hF0 : ∀ J, ¬ J ⊆ S → F J = 0 := fun J hJ => by simp [F, hJ]
  have key := retained_first_order ν A' c s y F eE (fun J => |CE J|) CE (fun _ => 0) k
    (by rw [← hS]; exact hF0) (by rw [← hS]; exact herr)
    (by rw [← hS]; exact htop) (by rw [← hS]; exact hdec) he (fun J => abs_nonneg _)
  rw [← hS] at key
  have hz : decErr S (fun _ => (0 : ℝ)) k = 0 := by simp [decErr]
  rw [hz, add_zero] at key
  exact key

/-- **Retained fitted CDF at full dimension, order-`d` baseline.** -/
theorem retained_full_d {m : ℕ} (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (m + 1)) (s : ℝ)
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
      exactErrD ν d y s S k A' Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c y),
          (standardArray (m + 1)).real {g | s < correlatedObservation A' g j}) + Bd / 2 := by
  have h1 := retained_exact_d ν d y s S k A' Elift c hS hn hD hs hσ hA' hdiag hlift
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

/-- The full order-`d` correction at threshold `s`: covariance term, cubic and higher terms. -/
def innerCd (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (m + 1)) (c lam : ℝ) (k : ℕ)
    (B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (s : ℝ) : ℝ :=
  (∑ j, ∑ l, Δ s j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2 +
    corrSum (keepColumns c y) (edgeCJd ν d y s) k

/-- **Inner comparison at full dimension, order-`d` baseline.** -/
theorem inner_shifted_d (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (m + 1)) (s t : ℝ)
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
      (exactErrD ν d y s S k A' Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c y),
          (standardArray (m + 1)).real {g | s < correlatedObservation A' g j}) + Bd / 2) +
      L * |s - t| +
      K * (|s - t| + |innerCd ν d y c lam k B₀ Δ t| / gt lam B₀ t) *
        (|innerCd ν d y c lam k B₀ Δ t| / gt lam B₀ t) :=
  shift_of_expansion A B₀ hl hcov₀ hK hD (innerCd ν d y c lam k B₀ Δ) hf s _ hR
    (retained_full_d ν d y s S k A A' B₀ B₁ (Δ s) hl Elift c hS hn hDv hs hσ hA' hdiag hlift hcov₀
      hcov₁ hΔ hB) hC

end Section811
end OrdinaryWildThreeHalves
