/-
  §8.12, the per-intersection chain at the actual columns: exceedance of an intersection `J`
  through an enumeration of `J` (`exceed_enum`), the actual columns against the Edgeworth weight of
  their lift (`column_edge`, from `column_orthant_lift` plus the lifted Edgeworth comparison), and
  the masked Gaussian exceedance against the base row form (`mask_base_weight`). These are the
  `herr`/`hdec` inputs of `retained_first_order`.
-/
import SelfNormalized.Section812Exceed

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- Enumeration of an intersection. -/
abbrev enumJ {p : ℕ} (J : Finset (Fin p)) : Fin J.card → Fin p := fun l => J.orderEmbOfFin rfl l

theorem forall_mem_enum {p : ℕ} (J : Finset (Fin p)) (P : Fin p → Prop) :
    (∀ j ∈ J, P j) ↔ ∀ l, P (enumJ J l) := by
  constructor
  · intro h l; exact h _ (J.orderEmbOfFin_mem rfl l)
  · intro h j hj
    have : j ∈ Set.range (J.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hj
    obtain ⟨l, rfl⟩ := this
    exact h l

theorem exceed_enum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Vec p)
    (J : Finset (Fin p)) (s : ℝ) :
    μ.real (exceed X J s) = μ.real {ω | ∀ l, s < X ω (enumJ J l)} := by
  congr 1; ext ω; exact forall_mem_enum J (fun j => s < X ω j)

/-- **Actual columns against the Edgeworth weight of their lift.** The lifted Edgeworth comparison
(`lift_edge_unsmoothed`, error `Elift`) is the input `hlift`. -/
theorem column_edge (ν : ProbabilityMeasure ℝ) (y : Rows n p) (S J : Finset (Fin p)) (hJ : J ⊆ S)
    (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) {s : ℝ} (hs : 0 ≤ s) {Elift : ℝ}
    (hlift : |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
        orthant (fun _ => s)) -
      ∫ x in gaussVec ν (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹' orthant (fun _ => s),
        edgeρ ν x ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      Elift) :
    |maskMass (sample ν n) S (fun w : Vec n => fun j => column (resample y w) j) J s -
      ∫ x in gaussVec ν (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹' orthant (fun _ => s),
        edgeρ ν x ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      (sample ν n).real {w | ∃ j ∈ Finset.univ.image (enumJ J),
        |linStat y (natScale y) w j - s * (1 + quadDev y (natScale y) w j / 2)| ≤
          s * quadDev y (natScale y) w j ^ 2 / 2} + Elift := by
  have hcol := column_orthant_lift ν y (enumJ J) hn hD hs
  have hm : maskMass (sample ν n) S (fun w : Vec n => fun j => column (resample y w) j) J s =
      (sample ν n).real {w | ∀ l, s < column (resample y w) (enumJ J l)} := by
    unfold maskMass; rw [if_pos hJ, exceed_enum]
  rw [hm]
  calc _ ≤ |(sample ν n).real {w | ∀ l, s < column (resample y w) (enumJ J l)} -
          (sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
            orthant (fun _ => s))| +
        |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
            orthant (fun _ => s)) -
          ∫ x in gaussVec ν (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹' orthant (fun _ => s),
            edgeρ ν x ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add hcol hlift

/-- The masked Gaussian exceedance of `J ⊆ S` is the exceedance of the enumerated subvector. -/
theorem mask_gauss_enum (A : Matrix (Fin p) (Fin p) ℝ) (S J : Finset (Fin p)) (hJ : J ⊆ S)
    (s : ℝ) :
    maskMass (standardArray p) S (correlatedObservation A) J s =
      (stdPi (Fin p)).real {g | ∀ l, s < subObs A (enumJ J) g l} := by
  unfold maskMass; rw [if_pos hJ, exceed_enum]; rfl

/-- The first-order correction of an intersection: covariance term plus cubic Edgeworth term. -/
def corrJ (ν : ProbabilityMeasure ℝ) {k : ℕ} (AL RL : Fin k → Vec n) (lam : ℝ)
    (Bm Δ : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) : ℝ :=
  (∑ j, ∑ l, Δ j l * hessE lam (fun _ => s) Bm j l) / 2 +
    edgeCorr (fun i j => AL j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * RL j i)
      (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
        (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * RL j i) (edgeκ ν) (fun _ => s)

/-- **`hdec` for one intersection.** -/
theorem mask_base_weight (ν : ProbabilityMeasure ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (S J : Finset (Fin p)) (hJ : J ⊆ S) (hn : J.card ≤ n) (AL RL : Fin J.card → Vec n)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (Bm Δ : Matrix (Fin J.card) (Fin J.card) ℝ) {lam τ₀ c : ℝ} (hl : 0 < lam) (hτ : 0 ≤ τ₀)
    (hc : 0 ≤ c)
    (hB : ∀ u : Fin J.card → ℝ, ∑ l, (∑ j, u j * Bm j l) ^ 2 =
      ∑ m, (∑ l, u l * A (enumJ J l) m) ^ 2 - (lam + τ₀) * ∑ j, u j ^ 2)
    (hΔ : ∀ j l, liftCov ν AL RL j l - ∑ m, A (enumJ J j) m * A (enumJ J l) m = Δ j l)
    (hΔs : ∀ j l, Δ j l = Δ l j)
    (hpert : ∀ u, 0 ≤ τ₀ * ∑ j, u j ^ 2 + quadM Δ u)
    (hcb : ∀ u, τ₀ * ∑ j, u j ^ 2 + quadM Δ u ≤ c * ∑ j, u j ^ 2)
    (hdiag : ∀ l, ∑ m, A (enumJ J l) m ^ 2 ≠ 0) (s : ℝ) :
    |(∫ x in gaussVec ν AL RL ⁻¹' orthant (fun _ => s), edgeρ ν x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) -
      maskMass (standardArray p) S (correlatedObservation A) J s -
      corrJ ν AL RL lam Bm Δ s| ≤
      (3 * J.card / √lam) ^ 4 * (τ₀ ^ 2 + (c * J.card) ^ 2) * (3 * (J.card : ℝ) ^ 4) := by
  rw [mask_gauss_enum A S J hJ s]
  have := base_weight ν A (enumJ J) hn AL RL hσ Bm Δ hl hτ hc hB hΔ hΔs hpert hcb hdiag s
  unfold corrJ
  convert this using 2
  ring

end Section811
end OrdinaryWildThreeHalves
