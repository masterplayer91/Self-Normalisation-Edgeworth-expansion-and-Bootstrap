/-
  §8.11, the signed Bonferroni sieve for Theorem 4.2.
  Theorem 4.1's `finite_sieve` brackets two positive laws. For 4.2 the comparison family is the
  Edgeworth-corrected (signed) intersection family `F`, so the target is the Gaussian masked CDF
  plus the alternating sum of the corrections:
    `T = G(∅) + Σ_{i ≤ k+1} (-1)^i Σ_{|J|=i} (F_J - G_J)`.
  * `signed_sieve`: for positive weights `P`, `G` and any family `F`,
    `|P(∅) - T| ≤ Σ_{i ≤ k+1} Σ_{|J|=i} |P_J - F_J| + level P (k+1) + level G (k+1)`;
  * `retained_signed_sieve`: the same for the retained fitted CDF against the masked Gaussian CDF
    of Theorem 4.1, with `F_J` the Edgeworth intersection masses on retained sets.
  The Bonferroni bracket (`alt`, `sandwich`) is restated from the 4.1 file, where it is private.
-/
import SelfNormalized.Section811ColumnOrthant

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

def altS (k n : ℕ) : ℝ := ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * n.choose i

theorem altS_succ (k n : ℕ) : altS k (n + 1) = (-1 : ℝ) ^ k * n.choose k := by
  induction k with
  | zero => simp [altS]
  | succ k ih =>
    rw [altS, sum_range_succ]
    change altS k (n + 1) + _ = _
    rw [ih, pow_succ, Nat.choose_succ_succ]
    push_cast
    ring

theorem altS_zero (k : ℕ) : altS k 0 = 1 := by
  induction k with
  | zero => simp [altS]
  | succ k ih =>
    rw [altS, sum_range_succ]
    simpa [Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ k)] using ih

theorem altS_bounds (k n : ℕ) :
    (Even k → (if n = 0 then (1 : ℝ) else 0) ≤ altS k n) ∧
    (Odd k → altS k n ≤ (if n = 0 then (1 : ℝ) else 0)) := by
  cases n with
  | zero => simp [altS_zero]
  | succ n =>
    rw [altS_succ]
    simp only [Nat.succ_ne_zero, if_false]
    exact ⟨fun h => by rw [h.neg_one_pow, one_mul]; positivity,
           fun h => by rw [h.neg_one_pow, neg_one_mul]; simp⟩

/-- Level sum of an arbitrary intersection family. -/
def levelF {p : ℕ} (F : Finset (Fin p) → ℝ) (i : ℕ) : ℝ :=
  ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, F J

def psum {p : ℕ} (F : Finset (Fin p) → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ range (r + 1), (-1 : ℝ) ^ i * levelF F i

theorem levelF_count {p : ℕ} (w : Weights p) (i : ℕ) :
    levelF (intersection w) i = ∑ B, w B * (B.card.choose i : ℝ) := by
  unfold levelF intersection
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [← Finset.mul_sum, Finset.sum_boole]
  have he : ((univ : Finset (Fin p)).powersetCard i).filter (fun J => J ⊆ B) =
      B.powersetCard i := by
    ext J; simp [Finset.mem_powersetCard, and_comm]
  rw [he, Finset.card_powersetCard]

theorem psum_count {p : ℕ} (w : Weights p) (r : ℕ) :
    psum (intersection w) r = ∑ B, w B * altS r B.card := by
  unfold psum altS
  simp_rw [levelF_count, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro B _
  apply sum_congr rfl; intro i _
  ring

theorem sandwichS {p : ℕ} (P : Weights p) (hp : ∀ B, 0 ≤ P B) (r : ℕ) :
    (Even r → P ∅ ≤ psum (intersection P) r) ∧ (Odd r → psum (intersection P) r ≤ P ∅) := by
  have e : P ∅ = ∑ B, P B * (if B.card = 0 then 1 else 0) := by
    simp [mul_ite, Finset.card_eq_zero]
  rw [psum_count, e]
  exact ⟨fun h => sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ((altS_bounds r B.card).1 h) (hp B),
         fun h => sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ((altS_bounds r B.card).2 h) (hp B)⟩

theorem levelF_nonneg {p : ℕ} (P : Weights p) (hp : ∀ B, 0 ≤ P B) (i : ℕ) :
    0 ≤ levelF (intersection P) i :=
  Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun B _ =>
    mul_nonneg (hp B) (by split_ifs <;> norm_num)

/-- Bonferroni: the empty atom is within the top level of the partial sum. -/
theorem bonferroni_top {p : ℕ} (P : Weights p) (hp : ∀ B, 0 ≤ P B) (k : ℕ) :
    |P ∅ - psum (intersection P) (k + 1)| ≤ levelF (intersection P) (k + 1) := by
  have dif : psum (intersection P) (k + 1) =
      psum (intersection P) k + (-1 : ℝ) ^ (k + 1) * levelF (intersection P) (k + 1) := by
    unfold psum; rw [sum_range_succ]
  have l0 := levelF_nonneg P hp (k + 1)
  obtain ev | od := Nat.even_or_odd k
  · have eo := ev.add_odd odd_one
    rw [eo.neg_one_pow, neg_one_mul] at dif
    obtain ⟨_, pl⟩ := sandwichS P hp (k + 1)
    obtain ⟨pu, _⟩ := sandwichS P hp k
    have a := pl eo; have b := pu ev
    rw [abs_le]; constructor <;> linarith
  · have oe := od.add_odd odd_one
    rw [oe.neg_one_pow, one_mul] at dif
    obtain ⟨pu, _⟩ := sandwichS P hp (k + 1)
    obtain ⟨_, pl⟩ := sandwichS P hp k
    have a := pu oe; have b := pl od
    rw [abs_le]; constructor <;> linarith

theorem psum_diff {p : ℕ} (F₁ F₂ : Finset (Fin p) → ℝ) (r : ℕ) :
    |psum F₁ r - psum F₂ r| ≤
      ∑ i ∈ range (r + 1), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, |F₁ J - F₂ J| := by
  unfold psum levelF
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- **Signed sieve.** -/
theorem signed_sieve {p : ℕ} (P G : Weights p) (hp : ∀ B, 0 ≤ P B) (hg : ∀ B, 0 ≤ G B)
    (F : Finset (Fin p) → ℝ) (k : ℕ) :
    |P ∅ - (G ∅ + ∑ i ∈ range (k + 2),
        (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, (F J - intersection G J))| ≤
      (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        |intersection P J - F J|) +
        levelF (intersection P) (k + 1) + levelF (intersection G) (k + 1) := by
  have e : ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i *
      ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, (F J - intersection G J) =
      psum F (k + 1) - psum (intersection G) (k + 1) := by
    unfold psum levelF
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← sum_sub_distrib]
  rw [e]
  have b1 := bonferroni_top P hp k
  have b2 := bonferroni_top G hg k
  have b3 := psum_diff (intersection P) F (k + 1)
  have : P ∅ - (G ∅ + (psum F (k + 1) - psum (intersection G) (k + 1))) =
      (P ∅ - psum (intersection P) (k + 1)) +
        (psum (intersection P) (k + 1) - psum F (k + 1)) -
        (G ∅ - psum (intersection G) (k + 1)) := by ring
  rw [this]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add _ _) le_rfl).trans ?_
  linarith

/-- **Signed sieve for the retained fitted CDF.** -/
theorem retained_signed_sieve {n p : ℕ} (ν : ProbabilityMeasure ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (c t : ℝ) (x : Rows n p) (F : Finset (Fin p) → ℝ) (k : ℕ) :
    |retainedFitCDF ν c x t -
        (maskCDF (standardArray p) (keepColumns c x) (correlatedObservation A) t +
          ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
            (F J - maskMass (standardArray p) (keepColumns c x) (correlatedObservation A) J t))| ≤
      (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        |maskMass (sample ν n) (keepColumns c x)
          (fun w : Vec n => fun j => column (resample x w) j) J t - F J|) +
        levelF (fun J => maskMass (sample ν n) (keepColumns c x)
          (fun w : Vec n => fun j => column (resample x w) j) J t) (k + 1) +
        levelF (fun J => maskMass (standardArray p) (keepColumns c x)
          (correlatedObservation A) J t) (k + 1) := by
  classical
  set S := keepColumns c x
  set X : Vec n → Vec p := fun w => fun j => column (resample x w) j
  set γ := standardArray p
  haveI : IsProbabilityMeasure γ := Measure.pi.instIsProbabilityMeasure _
  set Y := correlatedObservation A
  have xm : ∀ j, Measurable (fun w => X w j) := fun j => by
    simp only [X]; unfold column resample; fun_prop
  have ym : ∀ j, Measurable (fun g => Y g j) := fun j => by
    simp only [Y]; unfold correlatedObservation; fun_prop
  set P := atoms (sample ν n) (maskPattern S X t)
  set G := atoms γ (maskPattern S Y t)
  have h := signed_sieve P G (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg) F k
  have iP : intersection P = fun J => maskMass (sample ν n) S X J t :=
    funext fun J => mask_atoms (sample ν n) S X xm J t
  have iG : intersection G = fun J => maskMass γ S Y J t := funext fun J => mask_atoms γ S Y ym J t
  have eP : P ∅ = maskCDF (sample ν n) S X t := mask_atom_empty (sample ν n) S X t
  have eG : G ∅ = maskCDF γ S Y t := mask_atom_empty γ S Y t
  have e : retainedFitCDF ν c x t = maskCDF (sample ν n) S X t := by
    unfold retainedFitCDF maskCDF; congr 1; ext w; simp [S, mem_keep, X]
  rw [iP, iG, eP, eG] at h
  rw [e]
  exact h

/-- **The retained fitted CDF against the Edgeworth-corrected target**, from per-intersection
errors `e_J` (on retained sets of order `≤ k+1`) and top-level corrections `g_J`. -/
theorem retained_expansion_bound {n p : ℕ} (ν : ProbabilityMeasure ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (c t : ℝ) (x : Rows n p) (F e g : Finset (Fin p) → ℝ) (k : ℕ)
    (hF0 : ∀ J, ¬ J ⊆ keepColumns c x → F J = 0)
    (herr : ∀ J, J ⊆ keepColumns c x → J.card ≤ k + 1 →
      |maskMass (sample ν n) (keepColumns c x)
        (fun w : Vec n => fun j => column (resample x w) j) J t - F J| ≤ e J)
    (htop : ∀ J, J.card = k + 1 → J ⊆ keepColumns c x →
      |F J - maskMass (standardArray p) (keepColumns c x) (correlatedObservation A) J t| ≤ g J)
    (he : ∀ J, 0 ≤ e J) (hg : ∀ J, 0 ≤ g J) :
    |retainedFitCDF ν c x t -
        (maskCDF (standardArray p) (keepColumns c x) (correlatedObservation A) t +
          ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
            (F J - maskMass (standardArray p) (keepColumns c x) (correlatedObservation A) J t))| ≤
      2 * (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, e J) +
        (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), g J) +
        2 * levelF (fun J => maskMass (standardArray p) (keepColumns c x)
          (correlatedObservation A) J t) (k + 1) := by
  classical
  set S := keepColumns c x
  set X : Vec n → Vec p := fun w => fun j => column (resample x w) j
  set Pm := fun J => maskMass (sample ν n) S X J t
  set Gm := fun J => maskMass (standardArray p) S (correlatedObservation A) J t
  have base := retained_signed_sieve ν A c t x F k
  have hPF : ∀ i ∈ range (k + 2), ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
      |Pm J - F J| ≤ e J := by
    intro i hi J hJ
    have hc : J.card ≤ k + 1 := by
      rw [(Finset.mem_powersetCard.mp hJ).2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hS : J ⊆ S
    · exact herr J hS hc
    · have : Pm J = 0 := by simp only [Pm, maskMass, if_neg hS]
      rw [this, hF0 J hS, sub_zero, abs_zero]; exact he J
  have s1 : ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, |Pm J - F J| ≤
      ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, e J :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun J hJ => hPF i hi J hJ
  have s2 : levelF Pm (k + 1) ≤
      (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, e J) +
        (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), g J) + levelF Gm (k + 1) := by
    unfold levelF
    have hmem : k + 1 ∈ range (k + 2) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have sub := Finset.single_le_sum (f := fun i => ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      e J) (fun i _ => Finset.sum_nonneg fun J _ => he J) hmem
    have pt : ∀ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), Pm J ≤ e J + g J + Gm J := by
      intro J hJ
      have hc := (Finset.mem_powersetCard.mp hJ).2
      by_cases hS : J ⊆ S
      · have a := herr J hS hc.le
        have b := htop J hc hS
        have := abs_le.mp a; have := abs_le.mp b
        linarith
      · have : Pm J = 0 := by simp only [Pm, maskMass, if_neg hS]
        have : Gm J = 0 := by simp only [Gm, maskMass, if_neg hS]
        linarith [he J, hg J]
    calc ∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), Pm J
        ≤ ∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), (e J + g J + Gm J) :=
          Finset.sum_le_sum pt
      _ = (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), e J) +
          (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), g J) +
          ∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), Gm J := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ _ := by linarith
  refine base.trans ?_
  show (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, |Pm J - F J|) +
    levelF Pm (k + 1) + levelF Gm (k + 1) ≤ _
  linarith

end Section811
end OrdinaryWildThreeHalves
