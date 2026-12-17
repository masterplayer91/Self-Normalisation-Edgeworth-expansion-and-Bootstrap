/-
  (W3), step 4: the cubic Edgeworth corrections summed over the sieve at full dimension.
  Each `edgeCJ J` is `∫ W · 1{∀ j ∈ J, s ≤ Vⱼ}` for one global Gaussian-side vector `V`
  (`edgeCJ_eq`), so the signed sieve sum `corrSum S edgeCJ k` equals `∫ W · altS(k+1)(#E)` with
  `E = {j ∈ S : s ≤ Vⱼ}` and differs from the full-dimension correction
  `edgeFull S = ∫ W · 1{∀ j ∈ S, Vⱼ < s}` by the level-`(k+2)` Bonferroni tail
  `Σ_{|J| = k+2, J ⊆ S} ∫ |W| 1{∀ j ∈ J, s ≤ Vⱼ}` (`corrSum_edge`).
-/
import SelfNormalized.Section812W3Cov

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

section Generic

variable {p : ℕ} {X : Type*}

/-- Indicator that every column of `J` exceeds `s`. -/
def exInd (V : X → Fin p → ℝ) (s : ℝ) (J : Finset (Fin p)) (x : X) : ℝ :=
  if ∀ j ∈ J, s ≤ V x j then 1 else 0

theorem mset_all [MeasurableSpace X] (J : Finset (Fin p)) (P : Fin p → Set X) (h : ∀ j, MeasurableSet (P j)) :
    MeasurableSet {x | ∀ j ∈ J, x ∈ P j} := by
  have : {x | ∀ j ∈ J, x ∈ P j} = ⋂ j ∈ J, P j := by ext; simp
  rw [this]; exact Finset.measurableSet_biInter J fun j _ => h j

theorem exInd_measurable [MeasurableSpace X] {V : X → Fin p → ℝ} (hV : Measurable V) (s : ℝ) (J : Finset (Fin p)) :
    Measurable (exInd V s J) := by
  unfold exInd
  refine Measurable.ite ?_ measurable_const measurable_const
  exact mset_all J (fun j => {x | s ≤ V x j})
    fun j => measurableSet_le measurable_const ((measurable_pi_apply j).comp hV)

theorem exInd_nonneg (V : X → Fin p → ℝ) (s : ℝ) (J : Finset (Fin p)) (x : X) :
    0 ≤ exInd V s J x := by unfold exInd; split_ifs <;> norm_num

theorem exInd_le_one (V : X → Fin p → ℝ) (s : ℝ) (J : Finset (Fin p)) (x : X) :
    exInd V s J x ≤ 1 := by unfold exInd; split_ifs <;> norm_num

/-- Number of columns of `S` exceeding `s`. -/
def exCount (V : X → Fin p → ℝ) (s : ℝ) (S : Finset (Fin p)) (x : X) : ℕ :=
  (S.filter fun j => s ≤ V x j).card

theorem count_univ (V : X → Fin p → ℝ) (s : ℝ) (S : Finset (Fin p)) (x : X) (i : ℕ) :
    ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, (if J ⊆ S then exInd V s J x else 0) =
      ((exCount V s S x).choose i : ℝ) := by
  have h1 : ∀ J ∈ (univ : Finset (Fin p)).powersetCard i, (if J ⊆ S then exInd V s J x else 0) =
      if J ⊆ S.filter (fun j => s ≤ V x j) then (1 : ℝ) else 0 := by
    intro J _
    unfold exInd
    by_cases hJ : J ⊆ S
    · rw [if_pos hJ]
      by_cases hP : ∀ j ∈ J, s ≤ V x j
      · rw [if_pos hP, if_pos]
        intro j hj; exact Finset.mem_filter.mpr ⟨hJ hj, hP j hj⟩
      · rw [if_neg hP, if_neg]
        intro hsub; exact hP fun j hj => (Finset.mem_filter.mp (hsub hj)).2
    · rw [if_neg hJ, if_neg]
      intro hsub; exact hJ fun j hj => (Finset.mem_filter.mp (hsub hj)).1
  rw [Finset.sum_congr rfl h1, Finset.sum_boole, exCount, ← Finset.card_powersetCard]
  congr 2
  ext J
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

theorem count_S (V : X → Fin p → ℝ) (s : ℝ) (S : Finset (Fin p)) (x : X) (i : ℕ) :
    ∑ J ∈ S.powersetCard i, exInd V s J x = ((exCount V s S x).choose i : ℝ) := by
  have h1 : ∀ J ∈ S.powersetCard i, exInd V s J x =
      if J ⊆ S.filter (fun j => s ≤ V x j) then (1 : ℝ) else 0 := by
    intro J hJ
    have hJS := (Finset.mem_powersetCard.mp hJ).1
    unfold exInd
    by_cases hP : ∀ j ∈ J, s ≤ V x j
    · rw [if_pos hP, if_pos]
      intro j hj; exact Finset.mem_filter.mpr ⟨hJS hj, hP j hj⟩
    · rw [if_neg hP, if_neg]
      intro hsub; exact hP fun j hj => (Finset.mem_filter.mp (hsub hj)).2
  rw [Finset.sum_congr rfl h1, Finset.sum_boole, exCount, ← Finset.card_powersetCard]
  congr 2
  ext J
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hc⟩, h⟩; exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩; exact ⟨⟨h.trans (Finset.filter_subset _ _), hc⟩, h⟩

/-- Indicator that no column of `S` exceeds `s`. -/
def noneInd (V : X → Fin p → ℝ) (s : ℝ) (S : Finset (Fin p)) (x : X) : ℝ :=
  if ∀ j ∈ S, V x j < s then 1 else 0

theorem noneInd_eq (V : X → Fin p → ℝ) (s : ℝ) (S : Finset (Fin p)) (x : X) :
    noneInd V s S x = if exCount V s S x = 0 then 1 else 0 := by
  unfold noneInd exCount
  congr 1
  apply propext
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [not_le]

theorem noneInd_measurable [MeasurableSpace X] {V : X → Fin p → ℝ} (hV : Measurable V) (s : ℝ)
    (S : Finset (Fin p)) : Measurable (noneInd V s S) := by
  unfold noneInd
  refine Measurable.ite ?_ measurable_const measurable_const
  exact mset_all S (fun j => {x | V x j < s})
    fun j => measurableSet_lt ((measurable_pi_apply j).comp hV) measurable_const

/-- Pointwise Bonferroni tail. -/
theorem altS_sub_le (k N : ℕ) :
    |altS (k + 1) N - (if N = 0 then 1 else 0)| ≤ (N.choose (k + 2) : ℝ) := by
  cases N with
  | zero => simp [altS_zero]
  | succ M =>
    rw [altS_succ, if_neg (Nat.succ_ne_zero M), sub_zero, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast]
    exact_mod_cast (Nat.choose_succ_succ M (k + 1)).symm ▸ Nat.le_add_right _ _

variable [MeasurableSpace X] (μ : Measure X)

/-- **Signed sieve of cubic corrections vs the full-dimension correction.** -/
theorem corrSum_tail {W : X → ℝ} (hW : Integrable W μ) {V : X → Fin p → ℝ} (hV : Measurable V)
    (s : ℝ) (S : Finset (Fin p)) (k : ℕ) :
    |corrSum S (fun J => ∫ x, W x * exInd V s J x ∂μ) k - ∫ x, W x * noneInd V s S x ∂μ| ≤
      ∑ J ∈ S.powersetCard (k + 2), ∫ x, |W x| * exInd V s J x ∂μ := by
  have hWe : ∀ J, Integrable (fun x => W x * exInd V s J x) μ := fun J => by
    have := hW.bdd_mul' (c := 1) (exInd_measurable hV s J).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (exInd_nonneg V s J x)]; exact exInd_le_one V s J x)
    simpa [mul_comm] using this
  have hWa : ∀ J, Integrable (fun x => |W x| * exInd V s J x) μ := fun J => by
    have := hW.abs.bdd_mul' (c := 1) (exInd_measurable hV s J).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (exInd_nonneg V s J x)]; exact exInd_le_one V s J x)
    simpa [mul_comm] using this
  have hWn : Integrable (fun x => W x * noneInd V s S x) μ := by
    have := hW.bdd_mul' (c := 1) (noneInd_measurable hV s S).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        unfold noneInd; split_ifs <;> norm_num)
    simpa [mul_comm] using this
  set g : X → ℝ := fun x => ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i *
    ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, (if J ⊆ S then W x * exInd V s J x else 0)
    with hg
  have hgi : ∀ J : Finset (Fin p), Integrable (fun x => if J ⊆ S then W x * exInd V s J x else 0) μ := by
    intro J; by_cases h : J ⊆ S
    · simp only [h, if_true]; exact hWe J
    · simp only [h, if_false]; exact integrable_zero _ _ _
  have hgint : Integrable g μ :=
    integrable_finset_sum _ fun i _ =>
      (integrable_finset_sum _ fun J _ => hgi J).const_mul _
  have hgI : ∫ x, g x ∂μ = corrSum S (fun J => ∫ x, W x * exInd V s J x ∂μ) k := by
    rw [hg, integral_finset_sum _ fun i _ =>
      (integrable_finset_sum _ fun J _ => hgi J).const_mul _]
    unfold corrSum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finset_sum _ fun J _ => hgi J]
    congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J ⊆ S <;> simp [h]
  have hgx : ∀ x, g x = W x * altS (k + 1) (exCount V s S x) := by
    intro x
    simp only [hg, altS]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        (if J ⊆ S then W x * exInd V s J x else 0) =
        W x * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
          (if J ⊆ S then exInd V s J x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs <;> simp
    rw [this, count_univ]; ring
  rw [← hgI, ← integral_sub hgint hWn, ← integral_finset_sum _ fun J _ => hWa J]
  refine (abs_integral_le_integral_abs).trans (integral_mono (hgint.sub hWn).abs
    (integrable_finset_sum _ fun J _ => hWa J) fun x => ?_)
  simp only
  rw [hgx, noneInd_eq, ← mul_sub, abs_mul, ← Finset.mul_sum, count_S]
  exact mul_le_mul_of_nonneg_left (altS_sub_le k _) (abs_nonneg _)

end Generic

variable {n p : ℕ}

/-- The cubic Edgeworth row weight. -/
def cubW (ν : ProbabilityMeasure ℝ) (x : Fin n → ℝ × ℝ) : ℝ := ∑ i, rowWeight (edgeκ ν) (x i)

/-- The full Gaussian-side lifted vector of all columns at threshold `s`. -/
def fullV (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) : (Fin n → ℝ × ℝ) → Fin p → ℝ :=
  gaussVec ν (liftA y id) (liftR y id s)

theorem cubW_integrable (ν : ProbabilityMeasure ℝ) :
    Integrable (cubW (n := n) ν)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h := ((edgeρ_memLp (ν := ν) (n := n)).integrable one_le_two).sub (integrable_const 1)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [edgeρ, cubW]

theorem edgeCJ_eq (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (J : Finset (Fin p)) :
    edgeCJ ν y s J = ∫ x, cubW ν x * exInd (fullV ν y s) s J x
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  unfold edgeCJ edgeCorr
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cubW, exInd]
  congr 1
  have hv : rowVec (fun i j => liftA y (enumJ J) j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
      liftR y (enumJ J) s j i)
      (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
        (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * liftR y (enumJ J) s j i) x =
      fun l => fullV ν y s x (enumJ J l) := by
    rw [← gaussVec_eq_rowVec]; rfl
  rw [hv]
  by_cases h : ∀ j ∈ J, s ≤ fullV ν y s x j
  · rw [if_pos h, Set.indicator_of_mem]; · rfl
    exact (forall_mem_enum J _).mp h
  · rw [if_neg h, Set.indicator_of_not_mem]
    intro hm; exact h ((forall_mem_enum J (fun j => s ≤ fullV ν y s x j)).mpr hm)

/-- The full-dimension cubic correction: no retained column exceeds `s`. -/
def edgeFull (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p)) : ℝ :=
  ∫ x, cubW ν x * noneInd (fullV ν y s) s S x
    ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))

/-- The level-`(k+2)` Bonferroni tail of the cubic corrections. -/
def edgeTail (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p)) (k : ℕ) :
    ℝ :=
  ∑ J ∈ S.powersetCard (k + 2), ∫ x, |cubW ν x| * exInd (fullV ν y s) s J x
    ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))

/-- **Sieve of cubic corrections = full-dimension correction up to the Bonferroni tail.** -/
theorem corrSum_edge (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p))
    (k : ℕ) :
    |corrSum S (edgeCJ ν y s) k - edgeFull ν y s S| ≤ edgeTail ν y s S k := by
  have h := corrSum_tail (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (cubW_integrable ν) (gaussVec_measurable ν (liftA y id) (liftR y id s)) s S k
  have he : edgeCJ ν y s = fun J => ∫ x, cubW ν x * exInd (fullV ν y s) s J x
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    funext (edgeCJ_eq ν y s)
  rw [he]; exact h

end Section811
end OrdinaryWildThreeHalves
