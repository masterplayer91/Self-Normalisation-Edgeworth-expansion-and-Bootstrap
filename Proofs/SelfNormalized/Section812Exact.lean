/-
  §8.12, the retained fitted CDF against the Gaussian with the *lifted* covariance. Each lifted
  Edgeworth weight equals the masked Gaussian exceedance for one global matrix `A'` with
  `A'A'ᵀ = liftCovG` plus its cubic correction, exactly (`exact_weight`). So the sieve carries no
  per-intersection covariance error (`retained_exact`); the covariance change is handled once at
  full dimension by `gaussMax_cov_second`.
-/
import SelfNormalized.Section812Retained
import SelfNormalized.Section812FullCov

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- The global lifted covariance of all columns at threshold `s`. -/
def liftCovG (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun j l => liftCov ν (liftA y id) (liftR y id s) j l

theorem liftCov_enum (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) {k : ℕ}
    (e : Fin k → Fin p) (j l : Fin k) :
    liftCov ν (liftA y e) (liftR y e s) j l = liftCovG ν y s (e j) (e l) := rfl

theorem quad_rows {k : ℕ} (A' : Matrix (Fin p) (Fin p) ℝ) (e : Fin k → Fin p) (r : Fin k → ℝ) :
    ∑ m, (∑ l, r l * A' (e l) m) ^ 2 = qf (fun j l => ∑ m, A' (e j) m * A' (e l) m) r := by
  simp only [qf, sq_lin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- **Exact lifted weight.** If `A'` realizes the lifted covariance on the enumerated columns,
the lifted Edgeworth weight is the Gaussian exceedance of `A'` plus the cubic correction. -/
theorem exact_weight (ν : ProbabilityMeasure ℝ) (A' : Matrix (Fin p) (Fin p) ℝ) {k : ℕ}
    (e : Fin k → Fin p) (AL RL : Fin k → Vec n)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' (e j) m * A' (e l) m = liftCov ν AL RL j l)
    (hdiag : ∀ l, ∑ m, A' (e l) m ^ 2 ≠ 0) (s : ℝ) :
    (∫ x in gaussVec ν AL RL ⁻¹' orthant (fun _ => s), edgeρ ν x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) =
      (stdPi (Fin p)).real {g | ∀ l, s < subObs A' e g l} +
      edgeCorr (fun i j => AL j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * RL j i)
          (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
            (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * RL j i) (edgeκ ν) (fun _ => s) := by
  have hcov : ∀ r : Fin k → ℝ, ∑ m, (∑ l, r l * A' (e l) m) ^ 2 =
      ∑ i, ((∑ j, r j * (AL j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * RL j i)) ^ 2 +
        (∑ j, r j * (Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
          (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * RL j i)) ^ 2) := fun r => by
    rw [quad_rows, ← qf_liftCov_rows ν AL RL hσ r]
    simp only [qf, hA']
  rw [edge_split, exceed_eq_orthant A' e _ _ hcov hdiag s]
  simp_rw [gaussVec_eq_rowVec]

/-- The cubic Edgeworth correction of an intersection (lifted coefficients at threshold `s`). -/
def edgeCJ (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (J : Finset (Fin p)) : ℝ :=
  edgeCorr (fun i j => liftA y (enumJ J) j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
      liftR y (enumJ J) s j i)
    (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
      (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * liftR y (enumJ J) s j i) (edgeκ ν) (fun _ => s)

/-- The lift error of an intersection (strip plus Edgeworth), zero off `S`. -/
def liftErr (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p))
    (Elift : Finset (Fin p) → ℝ) (J : Finset (Fin p)) : ℝ :=
  if J ⊆ S then |stripE ν y s J| + |Elift J| else 0

/-- The total error of the retained sieve against the lifted-covariance Gaussian. -/
def exactErr (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p)) (k : ℕ)
    (A' : Matrix (Fin p) (Fin p) ℝ) (Elift : Finset (Fin p) → ℝ) : ℝ :=
  2 * (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      liftErr ν y s S Elift J) +
    (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), |edgeCJ ν y s J|) +
    2 * levelF (fun J => maskMass (standardArray p) S (correlatedObservation A') J s) (k + 1)

/-- **Retained fitted CDF against the lifted-covariance Gaussian.** No per-intersection
covariance error: the remaining errors are the lift errors (strip and Edgeworth), the top-level
cubic corrections and the Bonferroni level term. -/
theorem retained_exact (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p))
    (k : ℕ) (A' : Matrix (Fin p) (Fin p) ℝ) (Elift : Finset (Fin p) → ℝ)
    (c : ℝ) (hS : S = keepColumns c y) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeW ν y s J| ≤ Elift J) :
    |retainedFitCDF ν c y s -
        maskCDF (standardArray p) (keepColumns c y) (correlatedObservation A') s -
        corrSum (keepColumns c y) (edgeCJ ν y s) k| ≤ exactErr ν y s S k A' Elift := by
  classical
  set CE := edgeCJ ν y s
  set eE := liftErr ν y s S Elift
  unfold exactErr
  rw [← hS]
  set F : Finset (Fin p) → ℝ := fun J => if J ⊆ S then edgeW ν y s J else 0
  set M := fun J => maskMass (standardArray p) S (correlatedObservation A') J s
  have hdec : ∀ J, J ⊆ S → J.card ≤ k + 1 → |F J - M J - CE J| ≤ 0 := fun J hJ _ => by
    simp only [F, M, hJ, if_true]
    rw [mask_gauss_enum A' S J hJ s, edgeW,
      exact_weight ν A' (enumJ J) _ _ hσ (fun j l => (hA' _ _).trans (liftCov_enum ν y s _ j l).symm)
        (fun l => hdiag _) s]
    simp [CE, edgeCJ]
  have herr : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (sample ν n) S (fun w : Vec n => fun j => column (resample y w) j) J s - F J| ≤
        eE J := fun J hJ hc => by
    simp only [F, eE, liftErr, hJ, if_true]
    refine (column_edge ν y S J hJ hn hD hs (hlift J hJ hc)).trans ?_
    exact add_le_add (le_abs_self _) (le_abs_self _)
  have htop : ∀ J, J.card = k + 1 → J ⊆ S → |F J - M J| ≤ |CE J| := fun J hc hJ => by
    have := hdec J hJ hc.le
    have h0 : F J - M J - CE J = 0 := abs_nonpos_iff.1 this
    rw [show F J - M J = CE J by linarith]
  have he : ∀ J, 0 ≤ eE J := fun J => by
    simp only [eE, liftErr]; split_ifs <;> positivity
  have hF0 : ∀ J, ¬ J ⊆ S → F J = 0 := fun J hJ => by simp [F, hJ]
  have key := retained_first_order ν A' c s y F eE (fun J => |CE J|) CE (fun _ => 0) k
    (by rw [← hS]; exact hF0) (by rw [← hS]; exact herr)
    (by rw [← hS]; exact htop) (by rw [← hS]; exact hdec) he (fun J => abs_nonneg _)
  rw [← hS] at key
  have hz : decErr S (fun _ => (0 : ℝ)) k = 0 := by simp [decErr]
  rw [hz, add_zero] at key
  exact key

/-- A factor of the global lifted covariance exists. -/
theorem exists_liftFactor (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) :
    ∃ A' : Matrix (Fin p) (Fin p) ℝ, ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l := by
  obtain ⟨D, -, hD, -⟩ := psd_factor (liftCovG ν y s)
    (fun j l => by
      simp only [liftCovG, liftCov]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun u => by
      have : quadM (liftCovG ν y s) u = qf (liftCov ν (liftA y id) (liftR y id s)) u := rfl
      rw [this, qf_liftCov_rows ν _ _ hσ u]
      positivity)
  exact ⟨D, hD⟩

/-- **Retained fitted CDF at full dimension.** The retained fitted CDF equals the base Gaussian
max CDF `G_A(s)` plus the covariance correction `½ Σ Δⱼₗ H̄ⱼₗ` and the cubic corrections, up to
the lift errors, the deleted columns and the `W1`-type interpolation bound `Bd/2`. -/
theorem retained_full {m : ℕ} (ν : ProbabilityMeasure ℝ) (y : Rows n (m + 1)) (s : ℝ)
    (S : Finset (Fin (m + 1))) (k : ℕ) (A A' B₀ B₁ Δ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {lam Bd : ℝ} (hl : 0 < lam) (Elift : Finset (Fin (m + 1)) → ℝ)
    (c : ℝ) (hS : S = keepColumns c y) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hs : 0 ≤ s)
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
    (hΔ : ∀ j l, ∑ a, B₁ j a * B₁ l a - ∑ a, B₀ j a * B₀ l a = Δ j l)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∫ q, interpD (interpG (sOrth lam (-(s • ones (m + 1)))) B₁ B₀) 0 B₁ B₀ t q ∂(P2k m)| ≤ Bd) :
    |retainedFitCDF ν c y s - gaussianMaxCDF A s -
        ((∑ j, ∑ l, Δ j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2 +
          corrSum (keepColumns c y) (edgeCJ ν y s) k)| ≤
      exactErr ν y s S k A' Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c y),
          (standardArray (m + 1)).real {g | s < correlatedObservation A' g j}) + Bd / 2 := by
  have h1 := retained_exact ν y s S k A' Elift c hS hn hD hs hσ hA' hdiag hlift
  have h2 := mask_gap A' (keepColumns c y) s
  have h3 := gaussMax_cov_second A' A B₁ B₀ Δ hl hcov₁ hcov₀ hΔ s hB
  set R := retainedFitCDF ν c y s
  set Mk := maskCDF (standardArray (m + 1)) (keepColumns c y) (correlatedObservation A') s
  set G' := gaussianMaxCDF A' s
  set G := gaussianMaxCDF A s
  set H := (∑ j, ∑ l, Δ j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2
  set Cs := corrSum (keepColumns c y) (edgeCJ ν y s) k
  have e : R - G - (H + Cs) = (R - Mk - Cs) + (Mk - G') + (G' - G - H) := by ring
  rw [e]
  refine (abs_add _ _).trans ?_
  refine (add_le_add_right (abs_add _ _) _).trans ?_
  linarith

end Section811
end OrdinaryWildThreeHalves
