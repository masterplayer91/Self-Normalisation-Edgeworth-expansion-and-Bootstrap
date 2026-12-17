/-
  GAP 6, part 5: row-quadratic form of the cubic sieve width.
  * `refCub_row`: the reference cubic sieve sum is a row sum `Σᵢ refRow i (wᵢ)`.
  * `rq_weighted`: weighted absolute row sums and squared row sums are a row-quadratic width.
  * `decErr_col`: block sums of column sizes reorganized per column.
-/
import SelfNormalized.Section814ILEdge
import SelfNormalized.Section814ColRQ

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- One row of a cubic contraction. -/
def cubRow {k : ℕ} (a b : Fin n → Fin k → ℝ) (κ' : Fin 4 → ℝ) (D3 : (Fin 3 → Fin k) → ℝ)
    (i : Fin n) : ℝ :=
  ∑ e : Fin 4, κ' e * ∑ ι : Fin 3 → Fin k,
    (∏ q : Fin 3, if (q : ℕ) < (e : ℕ) then a i (ι q) else b i (ι q)) * D3 ι

theorem cubLin_eq_rows {k : ℕ} (a b : Fin n → Fin k → ℝ) (κ' : Fin 4 → ℝ)
    (D3 : (Fin 3 → Fin k) → ℝ) : cubLin a b κ' D3 = ∑ i, cubRow a b κ' D3 i := rfl

theorem corrSum_sum (S : Finset (Fin p)) (f : Finset (Fin p) → Fin n → ℝ) (k : ℕ) :
    corrSum S (fun J => ∑ i, f J i) k = ∑ i, corrSum S (fun J => f J i) k := by
  unfold corrSum
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  split_ifs <;> simp

/-- The reference cubic sieve sum of row `i` at weight value `y`. -/
def refRow (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ)
    (i : Fin n) (y : ℝ) : ℝ :=
  corrSum T (fun J => cubRow (refA ν x J s (fun _ => y)) (refB ν x J s (fun _ => y)) (edgeκ ν)
    (D3 J) i) k

theorem refCub_row (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ)
    (w : Vec n) : corrSum T (refCub ν s x D3 w) k = ∑ i, refRow ν s x D3 T k i (w i) := by
  unfold refCub
  simp only [cubLin_eq_rows]
  rw [corrSum_sum]
  rfl

theorem refRow_measurable (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ)
    (i : Fin n) : Measurable (refRow ν s x D3 T k i) := by
  unfold refRow corrSum cubRow refA refB
  refine Finset.measurable_sum _ fun r _ => Measurable.const_mul
    (Finset.measurable_sum _ fun J _ => ?_) _
  split_ifs
  · refine Finset.measurable_sum _ fun e _ => Measurable.const_mul
      (Finset.measurable_sum _ fun ι _ => Measurable.mul_const
        (Finset.measurable_prod _ fun q _ => ?_) _) _
    split_ifs <;> fun_prop
  · exact measurable_const

/-- **Weighted absolute and squared row sums are a row-quadratic width.** -/
theorem rq_weighted {τ : Type*} [Fintype τ] (hn : 0 < n) (c d ε : τ → ℝ)
    (hc : ∀ t, 0 ≤ c t) (hd : ∀ t, 0 ≤ d t) (hε : ∀ t, 0 < ε t)
    (f g : τ → Fin n → ℝ → ℝ) (w : Vec n) :
    (∑ t, c t * |∑ i, f t i (w i)|) + ∑ t, d t * (∑ i, g t i (w i)) ^ 2 ≤
      rqFull (fun _ _ => (∑ t, c t * ε t) / 2 / n)
        (Sum.elim (fun t i y => Real.sqrt (c t / (2 * ε t)) * f t i y)
          (fun t i y => Real.sqrt (d t) * g t i y)) w := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold rqFull
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e0 : (n : ℝ) * ((∑ t, c t * ε t) / 2 / n) = ∑ t, c t * ε t / 2 := by
    rw [← sum_div]; field_simp; ring
  rw [e0]
  have h1 : ∀ t, c t * |∑ i, f t i (w i)| ≤
      c t * ε t / 2 + (∑ i, Real.sqrt (c t / (2 * ε t)) * f t i (w i)) ^ 2 := fun t => by
    rw [← mul_sum, mul_pow, Real.sq_sqrt (div_nonneg (hc t) (by linarith [hε t]))]
    set u := ∑ i, f t i (w i)
    have he := hε t
    have key : c t * |u| ≤ c t * (ε t / 2 + u ^ 2 / (2 * ε t)) := by
      refine mul_le_mul_of_nonneg_left ?_ (hc t)
      rw [show ε t / 2 + u ^ 2 / (2 * ε t) = (ε t ^ 2 + u ^ 2) / (2 * ε t) by field_simp; ring]
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (|u| - ε t), sq_abs u]
    calc c t * |u| ≤ c t * (ε t / 2 + u ^ 2 / (2 * ε t)) := key
      _ = c t * ε t / 2 + c t / (2 * ε t) * u ^ 2 := by field_simp; ring
  have h2 : ∀ t, d t * (∑ i, g t i (w i)) ^ 2 = (∑ i, Real.sqrt (d t) * g t i (w i)) ^ 2 :=
    fun t => by rw [← mul_sum, mul_pow, Real.sq_sqrt (hd t)]
  simp only [h2]
  have := sum_le_sum fun t (_ : t ∈ Finset.univ) => h1 t
  rw [sum_add_distrib] at this
  linarith

/-- Column weight of a block family. -/
def colWeight (T : Finset (Fin p)) (k : ℕ) (c : Finset (Fin p) → ℝ) (j : Fin p) : ℝ :=
  ∑ r ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard r,
    if J ⊆ T ∧ j ∈ J then c J else 0

/-- **Block sums of column sizes, per column.** -/
theorem decErr_col (T : Finset (Fin p)) (k : ℕ) (c : Finset (Fin p) → ℝ) (h : Fin p → ℝ) :
    decErr T (fun J => c J * ∑ j ∈ J, h j) k = ∑ j, colWeight T k c j * h j := by
  classical
  unfold decErr colWeight
  have e : ∀ J : Finset (Fin p), (if J ⊆ T then c J * ∑ j ∈ J, h j else 0) =
      ∑ j, (if J ⊆ T ∧ j ∈ J then c J else 0) * h j := fun J => by
    by_cases hJ : J ⊆ T
    · rw [if_pos hJ, mul_sum, ← sum_filter_add_sum_filter_not univ (fun j => j ∈ J)]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h0 : ∑ j ∈ univ.filter (fun j => j ∉ J),
          (if J ⊆ T ∧ j ∈ J then c J else 0) * h j = 0 :=
        sum_eq_zero fun j hj => by
          rw [mem_filter] at hj; rw [if_neg (fun h => hj.2 h.2), zero_mul]
      rw [h0, add_zero]
      exact sum_congr rfl fun j hj => by rw [if_pos ⟨hJ, hj⟩]
    · rw [if_neg hJ]
      exact (sum_eq_zero fun j _ => by rw [if_neg (fun h => hJ h.1), zero_mul]).symm
  simp only [e, Finset.sum_mul]
  calc _ = ∑ r ∈ range (k + 2), ∑ j, ∑ J ∈ (univ : Finset (Fin p)).powersetCard r,
        (if J ⊆ T ∧ j ∈ J then c J else 0) * h j := sum_congr rfl fun r _ => sum_comm
    _ = _ := sum_comm

theorem decErr_add (S : Finset (Fin p)) (r r' : Finset (Fin p) → ℝ) (k : ℕ) :
    decErr S (fun J => r J + r' J) k = decErr S r k + decErr S r' k := by
  unfold decErr
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun J _ => ?_
  split_ifs <;> simp

/-- Column sizes of the weight linearization. -/
def ρcol (x : Rows n p) (w : Vec n) (j : Fin p) : ℝ :=
  2 * (|quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n)
def μcol (x : Rows n p) (w : Vec n) (j : Fin p) : ℝ := |linW (colA x j) w / n|

/-- Block coefficients of the weight linearization. -/
def linKA (ν : ProbabilityMeasure ℝ) (s B : ℝ) (x : Rows n p) (μb : Finset (Fin p) → ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) : ℝ :=
  (∑ e : Fin 4, |edgeκ ν e|) * (∑ ι, |D3 J ι|) * linAJ ν s B x J (μb J)
def linKB (ν : ProbabilityMeasure ℝ) (s B : ℝ) (x : Rows n p) (μb : Finset (Fin p) → ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) : ℝ :=
  (∑ e : Fin 4, |edgeκ ν e|) * (∑ ι, |D3 J ι|) * linBJ ν s B x J (μb J)

theorem linRem_col (ν : ProbabilityMeasure ℝ) (s B : ℝ) (x : Rows n p)
    (μb : Finset (Fin p) → ℝ) (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ)
    (w : Vec n) (T : Finset (Fin p)) (k : ℕ) :
    decErr T (linRem ν s B x μb D3 w) k =
      ∑ j, colWeight T k (linKA ν s B x μb D3) j * ρcol x w j +
        ∑ j, colWeight T k (linKB ν s B x μb D3) j * μcol x w j := by
  rw [← decErr_col, ← decErr_col, ← decErr_add]
  unfold linRem linKA linKB ρJ μJ ρcol μcol
  congr 1
  funext J
  ring

theorem linK_nonneg (ν : ProbabilityMeasure ℝ) (s B : ℝ) (hB : 0 ≤ B) (x : Rows n p)
    (μb : Finset (Fin p) → ℝ) (hμb : ∀ J, 0 ≤ μb J)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) :
    0 ≤ linKA ν s B x μb D3 J ∧ 0 ≤ linKB ν s B x μb D3 J := by
  have hC1 : 0 ≤ linC1 ν s := by unfold linC1; positivity
  have hC2 : 0 ≤ linC2 ν s := by unfold linC2; positivity
  have hζ : ∀ i, 0 ≤ ζB B x J i := fun i => mul_nonneg hB (sum_nonneg fun _ _ => abs_nonneg _)
  have hK : 0 ≤ (∑ e : Fin 4, |edgeκ ν e|) * (∑ ι, |D3 J ι|) :=
    mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have hm := hμb J
  refine ⟨mul_nonneg hK ?_, mul_nonneg hK ?_⟩
  · unfold linAJ
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (hζ i) (by positivity))
  · unfold linBJ
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => by positivity)

theorem colWeight_nonneg (T : Finset (Fin p)) (k : ℕ) (c : Finset (Fin p) → ℝ)
    (hc : ∀ J, 0 ≤ c J) (j : Fin p) : 0 ≤ colWeight T k c j :=
  sum_nonneg fun _ _ => sum_nonneg fun J _ => by split_ifs; exacts [hc J, le_rfl]

/-- Row functions of the column sizes. -/
def qRow (x : Rows n p) (j : Fin p) (i : Fin n) (y : ℝ) : ℝ := colA x j i ^ 2 * (y ^ 2 - 1)
def lRow (x : Rows n p) (j : Fin p) (i : Fin n) (y : ℝ) : ℝ := colA x j i * y

theorem quadQ_rows (x : Rows n p) (j : Fin p) (w : Vec n) :
    quadQ (colA x j) w = ∑ i, qRow x j i (w i) := rfl
theorem linW_rows (x : Rows n p) (j : Fin p) (w : Vec n) :
    linW (colA x j) w = ∑ i, lRow x j i (w i) := rfl

/-- **Column sizes as a row-quadratic width.** For nonnegative column weights `a, b` and
`εQ, εL > 0`: `Σⱼ aⱼ ρcolⱼ + Σⱼ bⱼ μcolⱼ ≤ rqFull …`. -/
theorem colSizes_rq (hn : 0 < n) (x : Rows n p) (a b : Fin p → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) {εQ εL : ℝ} (hεQ : 0 < εQ) (hεL : 0 < εL) (w : Vec n) :
    ∑ j, a j * ρcol x w j + ∑ j, b j * μcol x w j ≤
      rqFull (fun _ _ => (∑ t : Fin p ⊕ Fin p, Sum.elim (fun j => 2 * a j) b t *
          Sum.elim (fun _ => εQ) (fun _ => εL) t) / 2 / n)
        (Sum.elim (fun (t : Fin p ⊕ Fin p) i y => Real.sqrt (Sum.elim (fun j => 2 * a j) b t /
            (2 * Sum.elim (fun _ => εQ) (fun _ => εL) t)) *
            Sum.elim (fun j i y => qRow x j i y) (fun j i y => lRow x j i y / n) t i y)
          (fun (t : Fin p ⊕ Fin p) i y => Real.sqrt (Sum.elim (fun j => 2 * a j / n) (fun _ => 0) t) *
            Sum.elim (fun j i y => lRow x j i y) (fun _ _ _ => 0) t i y)) w := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_trans (le_of_eq ?_) (rq_weighted hn _ _ _ (fun t => ?_) (fun t => ?_) (fun t => ?_)
    (Sum.elim (fun j i y => qRow x j i y) (fun j i y => lRow x j i y / n))
    (Sum.elim (fun j i y => lRow x j i y) (fun _ _ _ => 0)) w)
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Real.sqrt_zero, zero_mul,
      sum_const_zero, mul_zero, add_zero]
    have hdiv : ∀ j, ∑ i, lRow x j i (w i) / (n : ℝ) = (∑ i, lRow x j i (w i)) / n := fun j =>
      (Finset.sum_div _ _ _).symm
    simp only [hdiv]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [ρcol, μcol, quadQ_rows, linW_rows]
    ring
  · rcases t with j | j
    · simp only [Sum.elim_inl]; linarith [ha j]
    · simp only [Sum.elim_inr]; exact hb j
  · rcases t with j | j
    · simp only [Sum.elim_inl]; have := ha j; positivity
    · simp only [Sum.elim_inr]; exact le_rfl
  · rcases t with j | j
    · simp only [Sum.elim_inl]; exact hεQ
    · simp only [Sum.elim_inr]; exact hεL

end Section811
end OrdinaryWildThreeHalves
