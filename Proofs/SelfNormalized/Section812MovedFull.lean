/-
  §8.12, the moved experiment at full dimension. Shifting every column by the row sum
  `h₀ + liftSum α β w` moves the lift coefficients to `(liftA + α, liftR + β)`
  (`moved_column_lift`); each moved lifted Edgeworth weight is exactly the Gaussian exceedance of a
  global factor of the moved covariance plus its cubic correction (`exact_weight`); the generic
  sieve (`mask_exact_gen`) and the full-dimension interpolation (`gaussMax_cov_second`) then give
  `P(max_j col_j + h(w) ≤ t) = G_A(t - h₀) + ½ Σ Δ'' H̄ + corrSum(movedCJ) + errors`
  (`moved_full`, `moved_score`).
-/
import SelfNormalized.Section812GenSieve
import SelfNormalized.Section812Moved
import SelfNormalized.Section812Assemble

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- The global moved lifted covariance at threshold `u`. -/
def movedCovG (ν : ProbabilityMeasure ℝ) (y : Rows n p) (u : ℝ) (α β : Vec n) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun j l => liftCov ν (movedA y id α) (movedR y id u β) j l

theorem movedCov_enum (ν : ProbabilityMeasure ℝ) (y : Rows n p) (u : ℝ) (α β : Vec n) {k : ℕ}
    (e : Fin k → Fin p) (j l : Fin k) :
    liftCov ν (movedA y e α) (movedR y e u β) j l = movedCovG ν y u α β (e j) (e l) := rfl

/-- The moved columns `col_j + liftSum α β w` (to be compared with `t - h₀`). -/
def movedCols (y : Rows n p) (α β : Vec n) (w : Vec n) : Vec p :=
  fun j => column (resample y w) j + liftSum α β w

theorem movedCols_measurable (y : Rows n p) (α β : Vec n) (j : Fin p) :
    Measurable fun w => movedCols y α β w j := by
  unfold movedCols column resample liftSum; fun_prop

/-- The moved lifted Edgeworth weight of an intersection. -/
def movedEdgeW (ν : ProbabilityMeasure ℝ) (y : Rows n p) (u : ℝ) (α β : Vec n)
    (J : Finset (Fin p)) : ℝ :=
  ∫ x in gaussVec ν (movedA y (enumJ J) α) (movedR y (enumJ J) u β) ⁻¹' orthant (fun _ => u),
    edgeρ ν x ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))

/-- The moved cubic correction of an intersection. -/
def movedCJ (ν : ProbabilityMeasure ℝ) (y : Rows n p) (u : ℝ) (α β : Vec n)
    (J : Finset (Fin p)) : ℝ :=
  edgeCorr (fun i j => movedA y (enumJ J) α j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
      movedR y (enumJ J) u β j i)
    (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
      (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * movedR y (enumJ J) u β j i) (edgeκ ν) (fun _ => u)

/-- The moved lift error of an intersection, zero off `S`. -/
def movedErr (ν : ProbabilityMeasure ℝ) (y : Rows n p) (t h₀ : ℝ) (α β : Vec n)
    (S : Finset (Fin p)) (Elift : Finset (Fin p) → ℝ) (J : Finset (Fin p)) : ℝ :=
  if J ⊆ S then |movedStrip ν y (enumJ J) t h₀ α β| + |Elift J| else 0

/-- The total error of the moved sieve against the moved-covariance Gaussian. -/
def movedExactErr (ν : ProbabilityMeasure ℝ) (y : Rows n p) (t h₀ : ℝ) (α β : Vec n)
    (S : Finset (Fin p)) (k : ℕ) (A'' : Matrix (Fin p) (Fin p) ℝ)
    (Elift : Finset (Fin p) → ℝ) : ℝ :=
  2 * (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      movedErr ν y t h₀ α β S Elift J) +
    (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), |movedCJ ν y (t - h₀) α β J|) +
    2 * levelF (fun J => maskMass (standardArray p) S (correlatedObservation A'') J (t - h₀))
      (k + 1)

/-- **The moved sieve against the moved-covariance Gaussian.** -/
theorem moved_exact (ν : ProbabilityMeasure ℝ) (y : Rows n p) (t h₀ : ℝ) (α β : Vec n)
    (S : Finset (Fin p)) (k : ℕ) (A'' : Matrix (Fin p) (Fin p) ℝ)
    (Elift : Finset (Fin p) → ℝ) (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA'' : ∀ j l, ∑ m, A'' j m * A'' l m = movedCovG ν y (t - h₀) α β j l)
    (hdiag : ∀ l, ∑ m, A'' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (movedA y (enumJ J) α) (movedR y (enumJ J) (t - h₀) β) ⁻¹'
          orthant (fun _ => t - h₀)) - movedEdgeW ν y (t - h₀) α β J| ≤ Elift J) :
    |maskCDF (sample ν n) S (movedCols y α β) (t - h₀) -
        maskCDF (standardArray p) S (correlatedObservation A'') (t - h₀) -
        corrSum S (movedCJ ν y (t - h₀) α β) k| ≤ movedExactErr ν y t h₀ α β S k A'' Elift := by
  classical
  set F : Finset (Fin p) → ℝ := fun J => if J ⊆ S then movedEdgeW ν y (t - h₀) α β J else 0
  have hexact : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      F J = maskMass (standardArray p) S (correlatedObservation A'') J (t - h₀) +
        movedCJ ν y (t - h₀) α β J := fun J hJ _ => by
    simp only [F, hJ, if_true]
    rw [mask_gauss_enum A'' S J hJ, movedEdgeW,
      exact_weight ν A'' (enumJ J) _ _ hσ
        (fun j l => (hA'' _ _).trans (movedCov_enum ν y (t - h₀) α β _ j l).symm)
        (fun l => hdiag _) (t - h₀)]
    rfl
  have herr : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (sample ν n) S (movedCols y α β) J (t - h₀) - F J| ≤
        movedErr ν y t h₀ α β S Elift J := fun J hJ hc => by
    simp only [F, movedErr, hJ, if_true]
    have hm : maskMass (sample ν n) S (movedCols y α β) J (t - h₀) =
        (sample ν n).real {w | ∀ l, t < column (resample y w) (enumJ J l) +
          (h₀ + liftSum α β w)} := by
      unfold maskMass; rw [if_pos hJ, exceed_enum]
      congr 1; ext w
      simp only [Set.mem_setOf_eq, movedCols]
      exact forall_congr' fun l => ⟨fun h => by linarith, fun h => by linarith⟩
    rw [hm]
    have h1 := moved_column_lift ν y (enumJ J) hn hD t h₀ α β
    have h2 := hlift J hJ hc
    unfold movedStrip at *
    calc _ ≤ |(sample ν n).real {w | ∀ l, t < column (resample y w) (enumJ J l) +
              (h₀ + liftSum α β w)} -
            (sample ν n).real (liftVec (movedA y (enumJ J) α) (movedR y (enumJ J) (t - h₀) β) ⁻¹'
              orthant (fun _ => t - h₀))| +
          |(sample ν n).real (liftVec (movedA y (enumJ J) α) (movedR y (enumJ J) (t - h₀) β) ⁻¹'
              orthant (fun _ => t - h₀)) - movedEdgeW ν y (t - h₀) α β J| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _))
  have he : ∀ J, 0 ≤ movedErr ν y t h₀ α β S Elift J := fun J => by
    simp only [movedErr]; split_ifs <;> positivity
  have hF0 : ∀ J, ¬ J ⊆ S → F J = 0 := fun J hJ => by simp [F, hJ]
  exact mask_exact_gen (sample ν n) (movedCols y α β) (movedCols_measurable y α β) A'' S (t - h₀)
    F (movedCJ ν y (t - h₀) α β) (movedErr ν y t h₀ α β S Elift) k hF0 herr hexact he

/-- **The moved experiment at full dimension.** -/
theorem moved_full {m : ℕ} (ν : ProbabilityMeasure ℝ) (y : Rows n (m + 1)) (t h₀ : ℝ)
    (α β : Vec n) (S : Finset (Fin (m + 1))) (k : ℕ)
    (A A'' B₀ B₂ Δ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {lam Bd : ℝ} (hl : 0 < lam)
    (Elift : Finset (Fin (m + 1)) → ℝ) (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA'' : ∀ j l, ∑ m, A'' j m * A'' l m = movedCovG ν y (t - h₀) α β j l)
    (hdiag : ∀ l, ∑ m, A'' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (movedA y (enumJ J) α) (movedR y (enumJ J) (t - h₀) β) ⁻¹'
          orthant (fun _ => t - h₀)) - movedEdgeW ν y (t - h₀) α β J| ≤ Elift J)
    (hcov₀ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * B₀ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hcov₂ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A'' j l) ^ 2 =
      ∑ l, (∑ j, r j * B₂ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hΔ : ∀ j l, ∑ a, B₂ j a * B₂ l a - ∑ a, B₀ j a * B₀ l a = Δ j l)
    (hB : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      |∫ q, interpD (interpG (sOrth lam (-((t - h₀) • ones (m + 1)))) B₂ B₀) 0 B₂ B₀ θ q
        ∂(P2k m)| ≤ Bd) :
    |maskCDF (sample ν n) S (movedCols y α β) (t - h₀) - gaussianMaxCDF A (t - h₀) -
        ((∑ j, ∑ l, Δ j l * hessE lam (-((t - h₀) • ones (m + 1))) B₀ j l) / 2 +
          corrSum S (movedCJ ν y (t - h₀) α β) k)| ≤
      movedExactErr ν y t h₀ α β S k A'' Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ S),
          (standardArray (m + 1)).real {g | t - h₀ < correlatedObservation A'' g j}) + Bd / 2 := by
  have h1 := moved_exact ν y t h₀ α β S k A'' Elift hn hD hσ hA'' hdiag hlift
  have h2 := mask_gap A'' S (t - h₀)
  have h3 := gaussMax_cov_second A'' A B₂ B₀ Δ hl hcov₂ hcov₀ hΔ (t - h₀) hB
  set R := maskCDF (sample ν n) S (movedCols y α β) (t - h₀)
  set Mk := maskCDF (standardArray (m + 1)) S (correlatedObservation A'') (t - h₀)
  set G' := gaussianMaxCDF A'' (t - h₀)
  set G := gaussianMaxCDF A (t - h₀)
  set H := (∑ j, ∑ l, Δ j l * hessE lam (-((t - h₀) • ones (m + 1))) B₀ j l) / 2
  set Cs := corrSum S (movedCJ ν y (t - h₀) α β) k
  have e : R - G - (H + Cs) = (R - Mk - Cs) + (Mk - G') + (G' - G - H) := by ring
  rw [e]
  refine (abs_add _ _).trans ?_
  refine (add_le_add_right (abs_add _ _) _).trans ?_
  linarith

/-- The moved CDF over all columns vs over the kept columns `S`. -/
theorem moved_score [NeZero p] (ν : ProbabilityMeasure ℝ) (y : Rows n p) (t h₀ : ℝ)
    (α β : Vec n) (S : Finset (Fin p)) :
    |(sample ν n).real {w | score (resample y w) + (h₀ + liftSum α β w) ≤ t} -
        maskCDF (sample ν n) S (movedCols y α β) (t - h₀)| ≤
      ∑ j ∈ univ.filter (fun j => j ∉ S),
        (sample ν n).real {w | t - h₀ < movedCols y α β w j} := by
  classical
  set μ := sample ν n
  haveI : IsProbabilityMeasure μ := by simp only [μ]; infer_instance
  set X := movedCols y α β
  have xm := movedCols_measurable y α β
  set E₁ := {w | ∀ j ∈ S, X w j ≤ t - h₀}
  set E₂ := {w | ∀ j, X w j ≤ t - h₀}
  have hE : {w | score (resample y w) + (h₀ + liftSum α β w) ≤ t} = E₂ := by
    ext w
    simp only [Set.mem_setOf_eq, E₂, X, movedCols, score]
    constructor
    · intro h j
      have := Finset.le_sup' (column (resample y w)) (Finset.mem_univ j)
      linarith
    · intro h
      have : univ.sup' univ_nonempty (column (resample y w)) ≤ t - (h₀ + liftSum α β w) :=
        Finset.sup'_le _ _ fun j _ => by linarith [h j]
      linarith
  rw [hE]
  have hsub : E₂ ⊆ E₁ := fun w hw j _ => hw j
  have hm₂ : MeasurableSet E₂ := by
    simp only [E₂, Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (xm j) measurable_const
  have hdiff : E₁ \ E₂ ⊆ ⋃ j ∈ univ.filter (fun j => j ∉ S), {w | t - h₀ < X w j} := by
    intro w ⟨h1, h2⟩
    simp only [E₂, Set.mem_setOf_eq, not_forall, not_le] at h2
    obtain ⟨j, hj⟩ := h2
    have hjS : j ∉ S := fun hj' => absurd (h1 j hj') (not_le.mpr hj)
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS⟩) hj
  have hle : μ.real E₂ ≤ μ.real E₁ := measureReal_mono hsub
  have hdif : μ.real E₁ - μ.real E₂ ≤ ∑ j ∈ univ.filter (fun j => j ∉ S),
      μ.real {w | t - h₀ < X w j} := by
    calc μ.real E₁ - μ.real E₂ = μ.real (E₁ \ E₂) := by
          rw [measureReal_diff hsub hm₂]
      _ ≤ μ.real (⋃ j ∈ univ.filter (fun j => j ∉ S), {w | t - h₀ < X w j}) :=
          measureReal_mono hdiff
      _ ≤ _ := measureReal_biUnion_finset_le _ _
  unfold maskCDF
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  exact hdif

/-- **Shift back from `t - h₀` to `t`.** If the moved probability is `G_A(t-h₀) + C''(t-h₀)` up to
`Em`, the Gaussian max density is `K`-Lipschitz near `t` and `C''` is `L`-Lipschitz, then it is
`G_A(t) - h₀ g(t) + C''(t)` up to `Em + K h₀² + L|h₀|`. -/
theorem moved_shift_back {p : ℕ} (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t h₀ Pm Em K R L : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm t K R) (hR : |h₀| ≤ R) (C : ℝ → ℝ)
    (ha : |Pm - gaussianMaxCDF A (t - h₀) - C (t - h₀)| ≤ Em)
    (hC : |C (t - h₀) - C t| ≤ L * |h₀|) :
    |Pm - (gaussianMaxCDF A t - h₀ * gt lam Bm t + C t)| ≤ Em + K * h₀ ^ 2 + L * |h₀| := by
  have ht := shift_taylor_loc hK (Gt_hasDeriv hl Bm) hD t (-h₀) (by simpa using hR)
  rw [gaussMax_eq_Gt A Bm hl hcov] at ha ⊢
  simp only [sub_self, abs_zero, zero_add, abs_neg] at ht
  rw [← sub_eq_add_neg] at ht
  have hsq : K * |h₀| * |h₀| = K * h₀ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  rw [hsq] at ht
  calc |Pm - (Gt lam Bm t - h₀ * gt lam Bm t + C t)|
      = |(Pm - Gt lam Bm (t - h₀) - C (t - h₀)) +
          (Gt lam Bm (t - h₀) - Gt lam Bm t - -h₀ * gt lam Bm t) + (C (t - h₀) - C t)| := by
        ring_nf
    _ ≤ |Pm - Gt lam Bm (t - h₀) - C (t - h₀)| +
          |Gt lam Bm (t - h₀) - Gt lam Bm t - -h₀ * gt lam Bm t| + |C (t - h₀) - C t| :=
        (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
    _ ≤ _ := by linarith

end Section811
end OrdinaryWildThreeHalves
