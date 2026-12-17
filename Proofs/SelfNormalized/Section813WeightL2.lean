/-
  Polynomial `L²` bounds for the Edgeworth weights (used in the tail bounds):
  * `card_low_le`: `#{T ⊆ [n] : |T| ≤ d} ≤ (n+1)^d`;
  * `edgeρd_sq_le`: `∫ edgeρd² ≤ ((n+1)^d)² (1 + m₂)^d`, `m₂ = E rowWeight²`;
  * `cubW_sq_le`: `∫ cubW² ≤ n² m₂`;
  * `highW_sq_le`: `∫ highW² ≤ 2 (n+1)^{2d} (1+m₂)^d + 4 + 4 n² m₂`.
-/
import SelfNormalized.Section813TailBounds

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- The second moment of the cubic row weight. -/
def m2 (ν : ProbabilityMeasure ℝ) : ℝ :=
  ∫ q, rowWeight (edgeκ ν) q ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

theorem m2_nonneg (ν : ProbabilityMeasure ℝ) : 0 ≤ m2 ν :=
  integral_nonneg fun _ => sq_nonneg _

theorem pair_prod_integral {n : ℕ} (F : Fin n → ℝ × ℝ → ℝ) :
    ∫ x, ∏ i, F i (x i) ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∏ i, ∫ q, F i q ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let ms : ∀ _ : Fin n, MeasureSpace (ℝ × ℝ) := fun _ => ⟨(gaussianReal 0 1).prod (gaussianReal 0 1)⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => ℝ × ℝ) F ms
    (fun _ => inferInstanceAs (SigmaFinite ((gaussianReal 0 1).prod (gaussianReal 0 1))))

theorem card_low_le (n d : ℕ) :
    (((univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ d)).card : ℝ) ≤ ((n : ℝ) + 1) ^ d := by
  classical
  have hsub : (univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ d) ⊆
      (range (d + 1)).biUnion (fun t => (univ : Finset (Fin n)).powersetCard t) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    rw [Finset.mem_biUnion]
    exact ⟨T.card, Finset.mem_range.2 (Nat.lt_succ_of_le hT.2),
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ((∑ t ∈ range (d + 1), ((univ : Finset (Fin n)).powersetCard t).card : ℕ) : ℝ) ≤
      ((n : ℝ) + 1) ^ d := by
    rw [add_pow]
    push_cast
    refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, one_pow, mul_one]
    have hc : ((n.choose t : ℕ) : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
    have hd : (1 : ℝ) ≤ (d.choose t : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2
        (Nat.choose_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))).ne'
    nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) t]
  exact (Nat.cast_le.2 h1).trans h2

theorem prodF_integrable {n : ℕ} (F : Fin n → ℝ × ℝ → ℝ)
    (hF : ∀ l, Integrable (F l) ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    Integrable (fun x : Fin n → ℝ × ℝ => ∏ l, F l (x l))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let ms : MeasureSpace (ℝ × ℝ) := ⟨(gaussianReal 0 1).prod (gaussianReal 0 1)⟩
  haveI : IsProbabilityMeasure (volume : Measure (ℝ × ℝ)) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  have hvol : (volume : Measure (Fin n → ℝ × ℝ)) =
      Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1) := rfl
  have hF' : ∀ l, Integrable (F l) volume := hF
  rw [← hvol]
  exact Integrable.fintype_prod hF'

variable (ν : ProbabilityMeasure ℝ)

theorem edgeρd_sq_le (d : ℕ) {n : ℕ} :
    ∫ x, edgeρd ν d x ^ 2 ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      (((n : ℝ) + 1) ^ d) ^ 2 * (1 + m2 ν) ^ d := by
  classical
  set 𝒯 := (univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ d)
  set F : Finset (Fin n) → Fin n → ℝ × ℝ → ℝ := fun T l q =>
    if l ∈ T then rowWeight (edgeκ ν) q ^ 2 else 1
  have iF : ∀ T l, Integrable (F T l) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := fun T l => by
    simp only [F]; split_ifs
    · exact rowWeight_sq_integrable _
    · exact integrable_const _
  have iP : ∀ T, Integrable (fun x : Fin n → ℝ × ℝ => ∏ l, F T l (x l))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := fun T => by
    exact prodF_integrable (F T) (iF T)
  have hb : Integrable (fun x : Fin n → ℝ × ℝ => (𝒯.card : ℝ) * ∑ T ∈ 𝒯, ∏ l, F T l (x l))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_finset_sum _ fun T _ => iP T).const_mul _
  have hpt : ∀ x : Fin n → ℝ × ℝ, edgeρd ν d x ^ 2 ≤ (𝒯.card : ℝ) * ∑ T ∈ 𝒯, ∏ l, F T l (x l) := by
    intro x
    have hF : ∀ T, ∏ l, F T l (x l) = (∏ i ∈ T, rowWeight (edgeκ ν) (x i)) ^ 2 := by
      intro T
      have : ∀ l, F T l (x l) = if l ∈ T then rowWeight (edgeκ ν) (x l) ^ 2 else 1 :=
        fun l => by simp only [F]
      simp_rw [this]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow]
    simp_rw [hF]
    unfold edgeρd lowSum
    exact sq_sum_le_card_mul_sum_sq
  refine (integral_mono (edgeρd_sq_integrable (ν := ν) d) hb hpt).trans ?_
  rw [integral_const_mul, integral_finset_sum _ fun T _ => iP T]
  have hval : ∀ T, ∫ x, ∏ l, F T l (x l)
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤ (1 + m2 ν) ^ d ∨
      T.card > d := by
    intro T
    by_cases hT : T.card ≤ d
    · left
      rw [pair_prod_integral]
      have : ∀ l, ∫ q, F T l q ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
          if l ∈ T then m2 ν else 1 := fun l => by
        simp only [F]; split_ifs
        · rfl
        · simp
      simp_rw [this]
      simp only [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      calc m2 ν ^ T.card ≤ (1 + m2 ν) ^ T.card :=
            pow_le_pow_left₀ (m2_nonneg ν) (by linarith) _
        _ ≤ (1 + m2 ν) ^ d := pow_le_pow_right₀ (by linarith [m2_nonneg ν]) hT
    · right; omega
  have hsum : ∑ T ∈ 𝒯, ∫ x, ∏ l, F T l (x l)
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      (𝒯.card : ℝ) * (1 + m2 ν) ^ d := by
    calc _ ≤ ∑ _T ∈ 𝒯, (1 + m2 ν) ^ d := by
          refine Finset.sum_le_sum fun T hT => ?_
          rcases hval T with h | h
          · exact h
          · exact absurd (Finset.mem_filter.1 hT).2 (by omega)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hc := card_low_le n d
  have hc0 : (0 : ℝ) ≤ 𝒯.card := Nat.cast_nonneg _
  have hm : 0 ≤ (1 + m2 ν) ^ d := pow_nonneg (by linarith [m2_nonneg ν]) _
  calc (𝒯.card : ℝ) * ∑ T ∈ 𝒯, ∫ x, ∏ l, F T l (x l)
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
      ≤ (𝒯.card : ℝ) * ((𝒯.card : ℝ) * (1 + m2 ν) ^ d) := mul_le_mul_of_nonneg_left hsum hc0
    _ = (𝒯.card : ℝ) ^ 2 * (1 + m2 ν) ^ d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hc 2) hm

theorem cubW_sq_le {n : ℕ} :
    ∫ x, cubW ν x ^ 2 ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      (n : ℝ) ^ 2 * m2 ν := by
  classical
  set G : Fin n → Fin n → ℝ × ℝ → ℝ := fun i l q =>
    if l = i then rowWeight (edgeκ ν) q ^ 2 else 1
  have iG : ∀ i l, Integrable (G i l) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := fun i l => by
    simp only [G]; split_ifs
    · exact rowWeight_sq_integrable _
    · exact integrable_const _
  have hG : ∀ i (x : Fin n → ℝ × ℝ), ∏ l, G i l (x l) = rowWeight (edgeκ ν) (x i) ^ 2 := by
    intro i x
    simp only [G]
    rw [Finset.prod_ite_eq' univ i (fun l => rowWeight (edgeκ ν) (x l) ^ 2)]
    simp
  have iP : ∀ i, Integrable (fun x : Fin n → ℝ × ℝ => ∏ l, G i l (x l))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    fun i => prodF_integrable (G i) (iG i)
  have hval : ∀ i, ∫ x, ∏ l, G i l (x l)
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) = m2 ν := by
    intro i
    rw [pair_prod_integral]
    have : ∀ l, ∫ q, G i l q ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
        if l = i then m2 ν else 1 := fun l => by
      simp only [G]; split_ifs
      · rfl
      · simp
    simp_rw [this]
    rw [Finset.prod_ite_eq' univ i (fun _ => m2 ν)]
    simp
  have hb : Integrable (fun x : Fin n → ℝ × ℝ => (n : ℝ) * ∑ i, ∏ l, G i l (x l))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_finset_sum _ fun i _ => iP i).const_mul _
  have hpt : ∀ x : Fin n → ℝ × ℝ, cubW ν x ^ 2 ≤ (n : ℝ) * ∑ i, ∏ l, G i l (x l) := by
    intro x
    simp_rw [hG]
    unfold cubW
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n)))
      (f := fun i => rowWeight (edgeκ ν) (x i))
    simpa using this
  refine (integral_mono (cubW_sq_integrable ν) hb hpt).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finset_sum _ fun i _ => iP i]
  simp_rw [hval]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem highW_sq_le (d : ℕ) {n : ℕ} :
    ∫ x, highW ν d x ^ 2 ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      2 * ((((n : ℝ) + 1) ^ d) ^ 2 * (1 + m2 ν) ^ d) + 4 + 4 * ((n : ℝ) ^ 2 * m2 ν) := by
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)) := inferInstance
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin n =>
      (gaussianReal 0 1).prod (gaussianReal 0 1)) := Measure.pi.instIsProbabilityMeasure _
  have h1 := edgeρd_sq_le ν d (n := n)
  have h2 := cubW_sq_le ν (n := n)
  have i1 := edgeρd_sq_integrable (ν := ν) d (n := n)
  have i2 := cubW_sq_integrable (n := n) ν
  have hb : Integrable (fun x => 2 * edgeρd ν d x ^ 2 + (4 + 4 * cubW ν x ^ 2))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (i1.const_mul 2).add ((integrable_const 4).add (i2.const_mul 4))
  have hpt : ∀ x : Fin n → ℝ × ℝ, highW ν d x ^ 2 ≤ 2 * edgeρd ν d x ^ 2 + (4 + 4 * cubW ν x ^ 2) := by
    intro x
    have e : highW ν d x = edgeρd ν d x - (1 + cubW ν x) := by
      simp [highW, edgeρ, cubW]
    rw [e]
    nlinarith [sq_nonneg (edgeρd ν d x + (1 + cubW ν x)), sq_nonneg (1 - cubW ν x)]
  refine (integral_mono (highW_sq_integrable ν d) hb hpt).trans ?_
  have hi : Integrable (fun x : Fin n → ℝ × ℝ => 4 + 4 * cubW ν x ^ 2)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_const _).add (i2.const_mul 4)
  rw [integral_add (f := fun x => 2 * edgeρd ν d x ^ 2) (i1.const_mul 2) hi,
    integral_add (f := fun _ => (4 : ℝ)) (g := fun x => 4 * cubW ν x ^ 2) (integrable_const _)
      (i2.const_mul 4), integral_const_mul, integral_const_mul, integral_const]
  simp only [measureReal_univ_eq_one, smul_eq_mul, one_mul]
  linarith

end Section811
end OrdinaryWildThreeHalves
