/-
  Bootstrap crossing constants from a leverage bound.

  The two halves can be chosen separately for each column. The damping
  exponent uses the total energy in a half, so no individual coefficient
  has to attain the cutoff. The same halves work for both factory widths.
-/
import SelfNormalized.Section814InnerX
import SelfNormalized.Section814W4Rate

open Real MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n m : ℕ}

private theorem energy_count_le {a : Vec n} (ha : ∑ i, a i ^ 2 = 1)
    {M : ℝ} (hM : 0 < M) (hmax : ∀ i, a i ^ 2 ≤ M) :
    ⌊1 / (4 * M)⌋₊ ≤ n := by
  have hm : (1 : ℝ) ≤ (n : ℝ) * M := by
    calc
      1 = ∑ i, a i ^ 2 := ha.symm
      _ ≤ ∑ _i : Fin n, M := sum_le_sum fun i _ => hmax i
      _ = _ := by simp
  have hn : (1 : ℝ) / (4 * M) ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact_mod_cast (Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / (4 * M))).trans hn

/-- Number of damping factors certified by one quarter of a unit of energy. -/
def energyIndices (n : ℕ) (M : ℝ) : Finset (Fin n) :=
  univ.map (Fin.castLEEmb (min_le_right ⌊1 / (4 * M)⌋₊ n))

theorem energyIndices_card {a : Vec n} (ha : ∑ i, a i ^ 2 = 1)
    {M : ℝ} (hM : 0 < M) (hmax : ∀ i, a i ^ 2 ≤ M) :
    (energyIndices n M).card = ⌊1 / (4 * M)⌋₊ := by
  rw [energyIndices, card_map, card_univ, Fintype.card_fin, min_eq_left (energy_count_le ha hM hmax)]

theorem energyIndices_floor {a : Vec n} (ha : ∑ i, a i ^ 2 = 1)
    {M : ℝ} (hM : 0 < M) (hmax : ∀ i, a i ^ 2 ≤ M) {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Real.exp (-(c * u ^ 2)) ^ (energyIndices n M).card ≤
      Real.exp (c * u ^ 2 - c * u ^ 2 / (4 * M)) := by
  rw [energyIndices_card ha hM hmax, ← Real.exp_nat_mul, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (1 / (4 * M))).le
    (mul_nonneg hc.le (sq_nonneg u))
  rw [← mul_one_div (c * u ^ 2) (4 * M)]
  linarith

private theorem energyIndices_le {M u S : ℝ} (n : ℕ) (hM : 0 < M) (hS : 1 / 4 ≤ S) :
    ((energyIndices n M).card : ℝ) * u ^ 2 ≤ (u / Real.sqrt M) ^ 2 * S := by
  have hN : ((energyIndices n M).card : ℝ) ≤ 1 / (4 * M) := by
    rw [energyIndices, card_map, card_univ, Fintype.card_fin]
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  calc
    _ ≤ 1 / (4 * M) * u ^ 2 := mul_le_mul_of_nonneg_right hN (sq_nonneg _)
    _ = (u / Real.sqrt M) ^ 2 * (1 / 4) := by
      rw [div_pow, Real.sq_sqrt hM.le]
      field_simp
      left; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (sq_nonneg _)

/-- Both half energies are at least one quarter. -/
theorem column_halves {x : Rows n (m + 1)} {T : Finset (Fin (m + 1))}
    (hD : ∀ j ∈ T, 0 < ∑ i, dev x i j ^ 2)
    {M : ℝ} (hM4 : M ≤ 1 / 4) (hmax : ∀ j ∈ T, ∀ i, colA x j i ^ 2 ≤ M) :
    ∃ I : Fin (m + 1) → Finset (Fin n), ∀ j ∈ T,
      1 / 4 ≤ ∑ i, onI (I j) (colA x j) i ^ 2 ∧
      1 / 4 ≤ ∑ i, onI (I j)ᶜ (colA x j) i ^ 2 := by
  classical
  have hh : ∀ j, ∃ I : Finset (Fin n), j ∈ T →
      1 / 4 ≤ ∑ i, onI I (colA x j) i ^ 2 ∧
      1 / 4 ≤ ∑ i, onI Iᶜ (colA x j) i ^ 2 := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨I, h₁, h₂⟩ := exists_halves (colA x j) (colA_sq_sum x j (hD j hj))
        (fun i => (hmax j hj i).trans hM4)
      exact ⟨I, fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨∅, fun hj' => (hj hj').elim⟩
  choose I hI using hh
  exact ⟨I, hI⟩

/-- The crossing data at tilt `θ = s`, cutoff `u₁ / √M`, with tails controlled
by `lam = L s²` and `lam' = 2L`. The main exponent loses at most a constant. -/
def CrossData.ofEnergy {ν : ProbabilityMeasure ℝ} {x : Rows n (m + 1)}
    {T : Finset (Fin (m + 1))} {B c u₁ T₀ M s L : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c) (hu : 0 < u₁) (hs : 0 < s) (hL : 0 ≤ L)
    (hdamp : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hM : 0 < M) (ht : s * Real.sqrt M ≤ T₀) (hτ : s * Real.sqrt M * B ≤ 1)
    (hD : ∀ j ∈ T, 0 < ∑ i, dev x i j ^ 2) (hmax : ∀ j ∈ T, ∀ i, colA x j i ^ 2 ≤ M)
    {I : Fin (m + 1) → Finset (Fin n)}
    (hI : ∀ j ∈ T, 1 / 4 ≤ ∑ i, onI (I j) (colA x j) i ^ 2 ∧
      1 / 4 ≤ ∑ i, onI (I j)ᶜ (colA x j) i ^ 2) :
    CrossData ν B x T s I c u₁ T₀ (u₁ / Real.sqrt M) s (1 / s ^ 2) (1 / s) (L * s ^ 2) (2 * L) where
  hθ0 := hs.le
  hc := hc
  hu₁ := hu
  hs := hs
  hη := by positivity
  hω := by positivity
  hlam := by positivity
  hlam' := by positivity
  hD := hD
  hS₁ := fun j hj => lt_of_lt_of_le (by norm_num) (hI j hj).1
  hS₂ := fun j hj => lt_of_lt_of_le (by norm_num) (hI j hj).2
  hdampT := hdamp
  hθa := fun j hj i => by
    rw [abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (hmax j hj i)) hs.le).trans ht
  ha := fun j hj i => by
    refine (mul_le_mul_of_nonneg_left (hmax j hj i) (sq_nonneg _)).trans ?_
    rw [div_pow, Real.sq_sqrt hM.le, div_mul_cancel₀ _ hM.ne']
  hτ := fun j hj i => by
    rw [abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (hmax j hj i)) hs.le) hB).trans hτ
  Is₁ := fun _ => energyIndices n M
  Is₂ := fun _ => energyIndices n M
  hI₁ := fun j hj => energyIndices_le n hM (hI j hj).1
  hI₂ := fun j hj => energyIndices_le n hM (hI j hj).2

end Section811
end OrdinaryWildThreeHalves
