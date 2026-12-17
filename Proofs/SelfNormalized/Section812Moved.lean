/-
  §8.12, the moved experiment lifted: with a row-sum shift `h(w) = h₀ + Σᵢ (αᵢwᵢ + βᵢ(wᵢ²-1))`,
  the moved exceedance `{col_j(w) + h(w) > t ∀ j ∈ J}` is the orthant event of the lifted vector
  with coefficients `(A + α, R(s) + β)` at `s = t - h₀`, up to a strip of width
  `|u| qd²/2 + |h̃ qd|/2` and the event `u < 0` (`moved_column_lift`).
-/
import SelfNormalized.Section812Retained

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

/-- Two events differing only inside `C`. -/
theorem measureReal_sub_le_of_symmDiff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A B C : Set Ω} (h1 : A ⊆ B ∪ C) (h2 : B ⊆ A ∪ C) :
    |μ.real A - μ.real B| ≤ μ.real C := by
  have m1 := (measureReal_mono h1 (μ := μ) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have m2 := (measureReal_mono h2 (μ := μ) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [abs_le]; constructor <;> linarith

theorem liftSum_add (a r α β w : Vec n) :
    liftSum (a + α) (r + β) w = liftSum a r w + liftSum α β w := by
  unfold liftSum; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

/-- The moved lifted coefficients. -/
def movedA {k : ℕ} (y : Rows n p) (e : Fin k → Fin p) (α : Vec n) : Fin k → Vec n :=
  fun l => liftA y e l + α

def movedR {k : ℕ} (y : Rows n p) (e : Fin k → Fin p) (s : ℝ) (β : Vec n) : Fin k → Vec n :=
  fun l => liftR y e s l + β

/-- **The moved exceedance against the moved lift.** -/
theorem moved_column_lift (ν : ProbabilityMeasure ℝ) {k : ℕ} (y : Rows n p) (e : Fin k → Fin p)
    (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (t h₀ : ℝ) (α β : Vec n) :
    |(sample ν n).real {w | ∀ l, t < column (resample y w) (e l) + (h₀ + liftSum α β w)} -
      (sample ν n).real (liftVec (movedA y e α) (movedR y e (t - h₀) β) ⁻¹'
        orthant (fun _ => t - h₀))| ≤
      (sample ν n).real ({w | ∃ l, |liftVec (movedA y e α) (movedR y e (t - h₀) β) w l - (t - h₀)|
          ≤ |t - h₀ - liftSum α β w| * quadDev y (natScale y) w (e l) ^ 2 / 2 +
            |liftSum α β w * quadDev y (natScale y) w (e l)| / 2} ∪
        {w | t - h₀ - liftSum α β w < 0}) := by
  set s := t - h₀
  set sc := natScale y
  have hsc : ∀ j, 0 < sc j := fun j => Real.sqrt_pos.mpr (div_pos (hD j) (Nat.cast_pos.mpr hn))
  set V := liftVec (movedA y e α) (movedR y e s β)
  -- algebraic identity
  have hV : ∀ w l, V w l - s + liftSum α β w * quadDev y sc w (e l) / 2 =
      linStat y sc w (e l) - (s - liftSum α β w) * (1 + quadDev y sc w (e l) / 2) := fun w l => by
    have h1 := liftVec_sub_eq y e hn hD s w l
    have h2 : V w l = liftVec (liftA y e) (liftR y e s) w l + liftSum α β w := by
      simp only [V, liftVec, movedA, movedR]
      exact liftSum_add _ _ _ _ _
    rw [h2]
    have : liftVec (liftA y e) (liftR y e s) w l = linStat y sc w (e l) -
        s * (1 + quadDev y sc w (e l) / 2) + s := by linarith
    rw [this]; ring
  clear_value V
  refine measureReal_sub_le_of_symmDiff _ (fun w hw => ?_) (fun w hw => ?_)
  · -- moved event, not in the lifted orthant
    by_cases hu : s - liftSum α β w < 0
    · exact Or.inr (Or.inr hu)
    by_cases hL : w ∈ V ⁻¹' orthant (fun _ => s)
    · exact Or.inl hL
    push_neg at hu
    simp only [Set.mem_preimage, orthant, Set.mem_setOf_eq, not_forall, not_le] at hL
    obtain ⟨l, hl⟩ := hL
    have hcol : s - liftSum α β w < column (resample y w) (e l) := by
      have := hw l; simp only [s] at *; linarith
    have side := (column_lift_sandwich y sc w (e l) hu hn (hsc (e l))).1
    have hlow : ¬ (linStat y sc w (e l) ≤ (s - liftSum α β w) * (1 + quadDev y sc w (e l) / 2) -
        (s - liftSum α β w) * quadDev y sc w (e l) ^ 2 / 2) := fun hc =>
      absurd (side hc) (not_le.mpr hcol)
    push_neg at hlow
    refine Or.inr (Or.inl ⟨l, ?_⟩)
    have hid := hV w l
    have ha : |s - liftSum α β w| = s - liftSum α β w := abs_of_nonneg hu
    have hq := le_abs_self (liftSum α β w * quadDev y sc w (e l))
    have hq2 := neg_abs_le (liftSum α β w * quadDev y sc w (e l))
    have hq3 := abs_nonneg (liftSum α β w * quadDev y sc w (e l))
    have hpos : 0 ≤ |s - liftSum α β w| * quadDev y sc w (e l) ^ 2 / 2 := by positivity
    rw [ha] at hpos ⊢
    rw [abs_le]; constructor
    · linarith
    · have h0 : V w l - s < 0 := sub_neg.mpr hl
      have h5 : 0 ≤ (s - liftSum α β w) * quadDev y sc w (e l) ^ 2 / 2 +
          |liftSum α β w * quadDev y sc w (e l)| / 2 := add_nonneg hpos (by positivity)
      exact le_of_lt (lt_of_lt_of_le h0 h5)
  · -- lifted orthant, not the moved event
    by_cases hu : s - liftSum α β w < 0
    · exact Or.inr (Or.inr hu)
    push_neg at hu
    by_cases hM : ∀ l, t < column (resample y w) (e l) + (h₀ + liftSum α β w)
    · exact Or.inl hM
    push_neg at hM
    obtain ⟨l, hl⟩ := hM
    have hcol : column (resample y w) (e l) ≤ s - liftSum α β w := by simp only [s]; linarith
    have side := (column_lift_sandwich y sc w (e l) hu hn (hsc (e l))).2 hcol
    have hVl : s ≤ V w l := hw l
    refine Or.inr (Or.inl ⟨l, ?_⟩)
    have hid := hV w l
    have hq := le_abs_self (liftSum α β w * quadDev y sc w (e l))
    have hq2 := neg_abs_le (liftSum α β w * quadDev y sc w (e l))
    have hq3 := abs_nonneg (liftSum α β w * quadDev y sc w (e l))
    have hpos : 0 ≤ |s - liftSum α β w| * quadDev y sc w (e l) ^ 2 / 2 := by positivity
    have h0 : 0 ≤ V w l - s := sub_nonneg.mpr hVl
    rw [abs_le]; constructor
    · have h5 : 0 ≤ |s - liftSum α β w| * quadDev y sc w (e l) ^ 2 / 2 +
          |liftSum α β w * quadDev y sc w (e l)| / 2 := add_nonneg hpos (by positivity)
      exact le_trans (neg_nonpos.mpr h5) h0
    · linarith

/-- The moved strip event. -/
def movedStrip (ν : ProbabilityMeasure ℝ) {k : ℕ} (y : Rows n p) (e : Fin k → Fin p)
    (t h₀ : ℝ) (α β : Vec n) : ℝ :=
  (sample ν n).real ({w | ∃ l, |liftVec (movedA y e α) (movedR y e (t - h₀) β) w l - (t - h₀)|
      ≤ |t - h₀ - liftSum α β w| * quadDev y (natScale y) w (e l) ^ 2 / 2 +
        |liftSum α β w * quadDev y (natScale y) w (e l)| / 2} ∪
    {w | t - h₀ - liftSum α β w < 0})

/-- **Moved intersection weight.** The moved exceedance of the enumerated intersection equals the
base Gaussian exceedance at `s = t - h₀` plus the moved first-order correction, up to the moved
strip, the moved lifted Edgeworth error and the covariance remainder. -/
theorem moved_weight (ν : ProbabilityMeasure ℝ) (A : Matrix (Fin p) (Fin p) ℝ) {k : ℕ}
    (e : Fin k → Fin p) (y : Rows n p) (hn0 : 0 < n) (hn : k ≤ n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (t h₀ : ℝ) (α β : Vec n)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (Bm Δ : Matrix (Fin k) (Fin k) ℝ) {lam τ₀ c Elift : ℝ} (hl : 0 < lam) (hτ : 0 ≤ τ₀)
    (hc : 0 ≤ c)
    (hB : ∀ u : Fin k → ℝ, ∑ l, (∑ j, u j * Bm j l) ^ 2 =
      ∑ m, (∑ l, u l * A (e l) m) ^ 2 - (lam + τ₀) * ∑ j, u j ^ 2)
    (hΔ : ∀ j l, liftCov ν (movedA y e α) (movedR y e (t - h₀) β) j l -
      ∑ m, A (e j) m * A (e l) m = Δ j l)
    (hΔs : ∀ j l, Δ j l = Δ l j)
    (hpert : ∀ u, 0 ≤ τ₀ * ∑ j, u j ^ 2 + quadM Δ u)
    (hcb : ∀ u, τ₀ * ∑ j, u j ^ 2 + quadM Δ u ≤ c * ∑ j, u j ^ 2)
    (hdiag : ∀ l, ∑ m, A (e l) m ^ 2 ≠ 0)
    (hlift : |(sample ν n).real (liftVec (movedA y e α) (movedR y e (t - h₀) β) ⁻¹'
        orthant (fun _ => t - h₀)) -
      ∫ x in gaussVec ν (movedA y e α) (movedR y e (t - h₀) β) ⁻¹' orthant (fun _ => t - h₀),
        edgeρ ν x ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      Elift) :
    |(sample ν n).real {w | ∀ l, t < column (resample y w) (e l) + (h₀ + liftSum α β w)} -
      (stdPi (Fin p)).real {g | ∀ l, t - h₀ < subObs A e g l} -
      corrJ ν (movedA y e α) (movedR y e (t - h₀) β) lam Bm Δ (t - h₀)| ≤
      movedStrip ν y e t h₀ α β + Elift +
        (3 * k / √lam) ^ 4 * (τ₀ ^ 2 + (c * k) ^ 2) * (3 * (k : ℝ) ^ 4) := by
  have h1 := moved_column_lift ν y e hn0 hD t h₀ α β
  have h3 := base_weight ν A e hn _ _ hσ Bm Δ hl hτ hc hB hΔ hΔs hpert hcb hdiag (t - h₀)
  unfold corrJ
  set P1 := (sample ν n).real {w | ∀ l, t < column (resample y w) (e l) + (h₀ + liftSum α β w)}
  set P2 := (sample ν n).real (liftVec (movedA y e α) (movedR y e (t - h₀) β) ⁻¹'
        orthant (fun _ => t - h₀))
  set W := ∫ x in gaussVec ν (movedA y e α) (movedR y e (t - h₀) β) ⁻¹' orthant (fun _ => t - h₀),
        edgeρ ν x ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
  unfold movedStrip
  have e1 : |P1 - P2| ≤ _ := h1
  rw [abs_le] at e1 hlift h3 ⊢
  constructor <;> linarith [e1.1, e1.2, hlift.1, hlift.2, h3.1, h3.2]

/-- Covariance of the shift row sum with a lifted column. -/
def shiftCross (ν : ProbabilityMeasure ℝ) (a r α β : Vec n) : ℝ :=
  ∑ i, (α i * a i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * (α i * r i + β i * a i) +
    ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * (β i * r i))

/-- Variance of the shift row sum. -/
def shiftVar (ν : ProbabilityMeasure ℝ) (α β : Vec n) : ℝ :=
  ∑ i, (α i ^ 2 + 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * (α i * β i) +
    ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * β i ^ 2)

/-- **Moved covariance.** Moving every lifted column by the same row sum adds the two cross
covariances and the shift variance. -/
theorem liftCov_moved (ν : ProbabilityMeasure ℝ) {k : ℕ} (A R : Fin k → Vec n) (α β : Vec n)
    (j l : Fin k) :
    liftCov ν (fun m => A m + α) (fun m => R m + β) j l =
      liftCov ν A R j l + shiftCross ν (A j) (R j) α β + shiftCross ν (A l) (R l) α β +
        shiftVar ν α β := by
  simp only [liftCov, shiftCross, shiftVar, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Section811
end OrdinaryWildThreeHalves
