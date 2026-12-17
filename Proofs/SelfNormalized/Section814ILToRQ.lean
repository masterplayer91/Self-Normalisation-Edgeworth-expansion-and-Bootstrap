/-
  The inner-width majorant `ILmajRaw` as a bundled row-quadratic width on good weights.
-/
import SelfNormalized.Section814RQGood
import SelfNormalized.Section814QMean

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-! ### Pieces -/

/-- `|Σᵢ fᵢ(wᵢ)|` width. -/
def absRQ (f : Fin n → ℝ → ℝ) (ε : ℝ) : RQ n :=
  RQ.mk' (fun _ _ => ε / 2 / n) (fun (_ : Unit) i y => f i y / Real.sqrt (2 * ε))

theorem absRQ_le (hn : 0 < n) (f : Fin n → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (w : Vec n) :
    |∑ i, f i (w i)| ≤ (absRQ f ε).eval w := abs_sum_le_rq hn f hε w

/-- Column-size width. -/
def colRQ (x : Rows n p) (a b : Fin p → ℝ) (εQ εL : ℝ) : RQ n :=
  RQ.mk' (fun _ _ => (∑ t : Fin p ⊕ Fin p, Sum.elim (fun j => 2 * a j) b t *
          Sum.elim (fun _ => εQ) (fun _ => εL) t) / 2 / n)
        (Sum.elim (fun (t : Fin p ⊕ Fin p) i y => Real.sqrt (Sum.elim (fun j => 2 * a j) b t /
            (2 * Sum.elim (fun _ => εQ) (fun _ => εL) t)) *
            Sum.elim (fun j i y => qRow x j i y) (fun j i y => lRow x j i y / n) t i y)
          (fun (t : Fin p ⊕ Fin p) i y => Real.sqrt (Sum.elim (fun j => 2 * a j / n) (fun _ => 0) t) *
            Sum.elim (fun j i y => lRow x j i y) (fun _ _ _ => 0) t i y))

theorem colRQ_le (hn : 0 < n) (x : Rows n p) (a b : Fin p → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) {εQ εL : ℝ} (hεQ : 0 < εQ) (hεL : 0 < εL) (w : Vec n) :
    ∑ j, a j * ρcol x w j + ∑ j, b j * μcol x w j ≤ (colRQ x a b εQ εL).eval w :=
  colSizes_rq hn x a b ha hb hεQ hεL w

/-- First `covLin` part. -/
def covEntRQ (x : Rows n p) (H : Matrix (Fin p) (Fin p) ℝ) : RQ n :=
  RQ.mk' (fun _ _ => 0) (fun t i y => Real.sqrt (covWt x H t) * covRow x t i y)

/-- Row function of `crossP`. -/
def crossRow (x : Rows n p) (j l : Fin p) (i : Fin n) (y : ℝ) : ℝ :=
  colA x j i * colA x l i * (y ^ 2 - 1)

/-- Deterministic part of `qMaj`. -/
def qConst (ν : ProbabilityMeasure ℝ) (x : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ) (s₁ B : ℝ)
    (j l : Fin p) : ℝ :=
  2 * (corrS x j l - ∑ a, A j a * A l a) ^ 2 +
    (s₁ ^ 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 * (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) +
      s₁ ^ 4 * ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) ^ 2 / 16 *
        (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) ^ 2)

/-- Coefficients and rows of the random part of `qMaj`. -/
def qCoef (n : ℕ) : Fin 5 → ℝ := ![3600, 3600, 3600, 3600 / n, 3600 / n]
def qG (x : Rows n p) (j l : Fin p) : Fin 5 → Fin n → ℝ → ℝ :=
  ![crossRow x j l, qRow x j, qRow x l, lRow x j, lRow x l]

theorem qMaj_rows (ν : ProbabilityMeasure ℝ) (x : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ)
    (s₁ B : ℝ) (j l : Fin p) (w : Vec n) :
    qMaj ν x A s₁ B j l w = ∑ u, qCoef n u * (∑ i, qG x j l u i (w i)) ^ 2 +
      3 * qConst ν x A s₁ B j l := by
  have e1 : crossP x j l w = ∑ i, crossRow x j l i (w i) := rfl
  have e2 : ∀ m, quadQ (colA x m) w = ∑ i, qRow x m i (w i) := fun m => quadQ_rows x m w
  have e3 : ∀ m, linW (colA x m) w = ∑ i, lRow x m i (w i) := fun m => rfl
  unfold qMaj qConst
  rw [e1, e2, e2, e3, e3, Fin.sum_univ_five]
  simp only [qCoef, qG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four]
  ring

theorem qCoef_nonneg (u : Fin 5) : 0 ≤ qCoef n u := by
  fin_cases u <;> simp [qCoef] <;> positivity

/-- Second-order block width (random part). -/
def qRQ (x : Rows n p) (W : Fin p → Fin p → ℝ) : RQ n :=
  RQ.mk' (fun _ _ => 0)
    (fun (q : Fin p × Fin p × Fin 5) i y => Real.sqrt (W q.1 q.2.1 * qCoef n q.2.2) *
      qG x q.1 q.2.1 q.2.2 i y)

theorem qRQ_eval (x : Rows n p) (W : Fin p → Fin p → ℝ) (hW : ∀ j l, 0 ≤ W j l) (w : Vec n) :
    (qRQ x W).eval w =
      ∑ j, ∑ l, W j l * ∑ u, qCoef n u * (∑ i, qG x j l u i (w i)) ^ 2 := by
  unfold qRQ RQ.eval RQ.mk' rqFull
  simp only [sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum (univ : Finset (Fin 5))]
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum (univ : Finset (Fin n)), mul_pow, Real.sq_sqrt (mul_nonneg (hW j l) (qCoef_nonneg u))]
  ring

/-- Deletion width summed over columns with weights. -/
def delSumRQ (x : Rows n p) (c₀ : ℝ) (W : Fin p → ℝ) : RQ n :=
  RQ.wsum W (fun d => (delRQ x c₀ d).ψ)
    (fun d (_ : Unit) i y => hit (cut1 n p c₀) (y * dev x i d) / 2)

theorem delSumRQ_eval (x : Rows n p) (c₀ : ℝ) (W : Fin p → ℝ) (hW : ∀ d, 0 ≤ W d) (w : Vec n) :
    (delSumRQ x c₀ W).eval w = ∑ d, W d * (delRQ x c₀ d).eval w :=
  RQ.eval_wsum W hW _ _ w

theorem refMaj_nonneg (ν : ProbabilityMeasure ℝ) (s : ℝ) {B : ℝ} (hB : 0 ≤ B) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) :
    0 ≤ refMaj ν s B x D3 J := by
  unfold refMaj
  have h2 : 0 ≤ linC2 ν s := by unfold linC2; positivity
  have hz : ∀ i, 0 ≤ ζB B x J i := fun i => by unfold ζB; positivity
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ => ?_)
  have := hz i
  positivity

theorem delWeight_nonneg (T : Finset (Fin p)) (k : ℕ) (C : Finset (Fin p) → ℝ)
    (hC : ∀ J, 0 ≤ C J) (d : Fin p) : 0 ≤ delWeight T k C d :=
  sum_nonneg fun _ _ => sum_nonneg fun J _ => by split_ifs; exacts [hC J, le_rfl]

theorem covAρ_nonneg (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) {B μb : ℝ} (hB : 0 ≤ B)
    (hμ : 0 ≤ μb) (H : Matrix (Fin p) (Fin p) ℝ) (j l : Fin p) : 0 ≤ covAρ ν x t B μb H j l := by
  unfold covAρ
  have hz : ∀ i, 0 ≤ ζP B x j l i := fun i => by unfold ζP; positivity
  have h1 : 0 ≤ ∑ i, ζP B x j l i * (2 * (ζP B x j l i + μb)) ^ 2 :=
    sum_nonneg fun i _ => by have := hz i; positivity
  have h2 : 0 ≤ ∑ i, ζP B x j l i * (2 * (ζP B x j l i + μb)) ^ 3 :=
    sum_nonneg fun i _ => by have := hz i; positivity
  positivity

theorem covAμ_nonneg (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) {B μb : ℝ} (hB : 0 ≤ B)
    (hμ : 0 ≤ μb) (H : Matrix (Fin p) (Fin p) ℝ) (j l : Fin p) : 0 ≤ covAμ ν x t B μb H j l := by
  unfold covAμ
  have hz : ∀ i, 0 ≤ ζP B x j l i := fun i => by unfold ζP; positivity
  have h2 : 0 ≤ ∑ i : Fin n, 2 * (2 * (ζP B x j l i + μb)) ^ 3 :=
    sum_nonneg fun i _ => by have := hz i; positivity
  positivity

/-- Reorganization of the pair-linear part into column sizes. -/
theorem pair_to_col (f g : Fin p → Fin p → ℝ) (ρ μ : Fin p → ℝ) (Reg : Finset (Fin p)) :
    (∑ j, ∑ l, if j ∈ Reg ∧ l ∈ Reg then f j l * (ρ j + ρ l) + g j l * (μ j + μ l) else 0) =
      ∑ j, (∑ l, ((if j ∈ Reg ∧ l ∈ Reg then f j l else 0) +
        (if l ∈ Reg ∧ j ∈ Reg then f l j else 0))) * ρ j +
      ∑ j, (∑ l, ((if j ∈ Reg ∧ l ∈ Reg then g j l else 0) +
        (if l ∈ Reg ∧ j ∈ Reg then g l j else 0))) * μ j := by
  have e : ∀ j l, (if j ∈ Reg ∧ l ∈ Reg then f j l * (ρ j + ρ l) + g j l * (μ j + μ l) else 0) =
      (if j ∈ Reg ∧ l ∈ Reg then f j l else 0) * ρ j +
      (if j ∈ Reg ∧ l ∈ Reg then f j l else 0) * ρ l +
      (if j ∈ Reg ∧ l ∈ Reg then g j l else 0) * μ j +
      (if j ∈ Reg ∧ l ∈ Reg then g j l else 0) * μ l := fun j l => by
    split_ifs <;> ring
  simp only [e, sum_add_distrib, add_mul]
  have s1 : ∑ j, ∑ l, (if j ∈ Reg ∧ l ∈ Reg then f j l else 0) * ρ l =
      ∑ j, ∑ l, (if l ∈ Reg ∧ j ∈ Reg then f l j else 0) * ρ j := by
    rw [Finset.sum_comm]
  have s2 : ∑ j, ∑ l, (if j ∈ Reg ∧ l ∈ Reg then g j l else 0) * μ l =
      ∑ j, ∑ l, (if l ∈ Reg ∧ j ∈ Reg then g l j else 0) * μ j := by
    rw [Finset.sum_comm]
  rw [s1, s2]
  simp only [Finset.sum_mul]
  ring

theorem sum_univ_ite_mem {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) (f : α → ℝ) :
    ∑ j, (if j ∈ T then f j else 0) = ∑ j ∈ T, f j := by
  rw [← Finset.sum_filter]; congr 1; ext j; simp

/-! ### The assembled inner width -/

section Assembled
variable {m : ℕ}

def ILaρ (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (t : ℝ) (k : ℕ)
    (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Reg T : Finset (Fin (m + 1))) (B μP : ℝ)
    (μb : Finset (Fin (m + 1)) → ℝ)
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ) (j : Fin (m + 1)) : ℝ :=
  (∑ l, ((if j ∈ Reg ∧ l ∈ Reg then covAρ ν x t B μP H j l else 0) +
    (if l ∈ Reg ∧ j ∈ Reg then covAρ ν x t B μP H l j else 0))) / 2 +
  colWeight T k (linKA ν t B x μb D3) j

def ILaμ (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (t : ℝ) (k : ℕ)
    (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Reg T : Finset (Fin (m + 1))) (B μP : ℝ)
    (μb : Finset (Fin (m + 1)) → ℝ)
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ) (j : Fin (m + 1)) : ℝ :=
  (∑ l, ((if j ∈ Reg ∧ l ∈ Reg then covAμ ν x t B μP H j l else 0) +
    (if l ∈ Reg ∧ j ∈ Reg then covAμ ν x t B μP H l j else 0))) / 2 +
  colWeight T k (linKB ν t B x μb D3) j

def ILWq (T : Finset (Fin (m + 1))) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t Cb ω η : ℝ)
    (j l : Fin (m + 1)) : ℝ :=
  if j ∈ T ∧ l ∈ T then η / 2 * (ω ^ 2 * pairW A t (16 * Cb) j l) else 0

def ILWd (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (t B : ℝ) (k : ℕ)
    (T : Finset (Fin (m + 1)))
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ) (d : Fin (m + 1)) : ℝ :=
  if d ∈ T then delWeight T k (refMaj ν t B x D3) d else 0

open scoped Classical in
def ILconst (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (c₁ t : ℝ) (k : ℕ)
    (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Reg T : Finset (Fin (m + 1)))
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (B Cb ω s₁ η ET HT : ℝ)
    (μb : Finset (Fin (m + 1)) → ℝ)
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ) : ℝ :=
  covCrude ν t H Reg / 2 + 2 * ET + 2 * HT + (1 / (2 * η) + 1) * decErr T (highMaj ν Cb t B A x μb) k +
    ∑ j, ∑ l, ILWq T A t Cb ω η j l * (3 * qConst ν x A s₁ B j l) +
    ∑ d, ILWd ν x t B k T D3 d * (if x ∈ omittedColumn c₁ d then 1 else 0)

/-- The inner width as one bundled row-quadratic width. -/
def ILrq (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (c₀ c₁ t : ℝ) (k : ℕ)
    (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Reg T : Finset (Fin (m + 1)))
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (B Cb ω s₁ η ET HT μP : ℝ)
    (μb : Finset (Fin (m + 1)) → ℝ)
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ) (εQ εL ε₁ ε₂ : ℝ) : RQ n :=
  ((((((covEntRQ x H).add
    (colRQ x (ILaρ ν x t k H Reg T B μP μb D3) (ILaμ ν x t k H Reg T B μP μb D3) εQ εL)).add
    (absRQ (fun i y => covF ν x t H Reg i y / 2) ε₁)).add
    (absRQ (fun i y => refRow ν t x D3 T k i y - ∫ y, refRow ν t x D3 T k i y ∂(ν : Measure ℝ)) ε₂)).add
    (qRQ x (ILWq T A t Cb ω η))).add
    (delSumRQ x c₀ (ILWd ν x t B k T D3))).add
    (RQ.const (ILconst ν x c₁ t k H Reg T A B Cb ω s₁ η ET HT μb D3))

/-- **`ILmajRaw` is majorized by the bundled width on good weights.** -/
theorem ILmajRaw_le_rq (ν : ProbabilityMeasure ℝ) (hn : 0 < n) (x : Rows n (m + 1))
    (c₀ c₁ t : ℝ) (k : ℕ)
    (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Reg T : Finset (Fin (m + 1)))
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {B Cb ω η : ℝ} (s₁ ET HT : ℝ) {μP : ℝ}
    {μb : Finset (Fin (m + 1)) → ℝ}
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ) {εQ εL ε₁ ε₂ : ℝ}
    (hB : 0 ≤ B) (hCb : 0 ≤ Cb) (hη : 0 < η) (hμP : 0 ≤ μP) (hμb : ∀ J, 0 ≤ μb J)
    (hεQ : 0 < εQ) (hεL : 0 < εL) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hh : 0 < cutH n (m + 1))
    (w : Vec n)
    (hQ0 : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2)
    (hL : ∀ j, linW (colA x j) w ^ 2 ≤ n / 4)
    (hqe : ∀ j ∈ T, ∀ l ∈ T, qEntry ν (resample x w) A s₁ j l ≤ qMaj ν x A s₁ B j l w) :
    ILmajRaw ν x (kfSel c₀ c₁ x) t k H Reg T A B Cb ω s₁ η ET HT μP μb D3 w ≤
      (ILrq ν x c₀ c₁ t k H Reg T A B Cb ω s₁ η ET HT μP μb D3 εQ εL ε₁ ε₂).eval w := by
  classical
  unfold ILrq
  simp only [RQ.eval_add, RQ.eval_const hn]
  unfold ILmajRaw
  -- covariance entries
  have h1 := covEnt_rq x H w hn hQ0 he hL
  -- column sizes
  have hpair := pair_to_col (covAρ ν x t B μP H) (covAμ ν x t B μP H) (ρcol x w) (μcol x w) Reg
  have haρ : ∀ j, 0 ≤ ILaρ ν x t k H Reg T B μP μb D3 j := fun j => by
    unfold ILaρ
    refine add_nonneg (div_nonneg (sum_nonneg fun l _ => add_nonneg ?_ ?_) (by norm_num))
      (colWeight_nonneg _ _ _ (fun J => (linK_nonneg ν t B hB x μb hμb D3 J).1) j)
    · split_ifs; exacts [covAρ_nonneg ν x t hB hμP H j l, le_rfl]
    · split_ifs; exacts [covAρ_nonneg ν x t hB hμP H l j, le_rfl]
  have haμ : ∀ j, 0 ≤ ILaμ ν x t k H Reg T B μP μb D3 j := fun j => by
    unfold ILaμ
    refine add_nonneg (div_nonneg (sum_nonneg fun l _ => add_nonneg ?_ ?_) (by norm_num))
      (colWeight_nonneg _ _ _ (fun J => (linK_nonneg ν t B hB x μb hμb D3 J).2) j)
    · split_ifs; exacts [covAμ_nonneg ν x t hB hμP H j l, le_rfl]
    · split_ifs; exacts [covAμ_nonneg ν x t hB hμP H l j, le_rfl]
  have h2 := colRQ_le hn x _ _ haρ haμ hεQ hεL w
  have e2 : ∑ j, ILaρ ν x t k H Reg T B μP μb D3 j * ρcol x w j +
      ∑ j, ILaμ ν x t k H Reg T B μP μb D3 j * μcol x w j =
      (∑ j, ∑ l, if j ∈ Reg ∧ l ∈ Reg then
        covAρ ν x t B μP H j l * (ρcol x w j + ρcol x w l) +
          covAμ ν x t B μP H j l * (μcol x w j + μcol x w l) else 0) / 2 +
      (∑ j, colWeight T k (linKA ν t B x μb D3) j * ρcol x w j +
        ∑ j, colWeight T k (linKB ν t B x μb D3) j * μcol x w j) := by
    rw [hpair]
    simp only [ILaρ, ILaμ, add_mul, sum_add_distrib, div_mul_eq_mul_div, ← sum_div]
    ring
  -- covF
  have h3 := absRQ_le hn (fun i y => covF ν x t H Reg i y / 2) hε₁ w
  have e3 : |∑ i, covF ν x t H Reg i (w i) / 2| = |∑ i, covF ν x t H Reg i (w i)| / 2 := by
    rw [← sum_div, abs_div, abs_two]
  simp only at h3
  rw [e3] at h3
  -- reference cubic
  have h4 := absRQ_le hn
    (fun i y => refRow ν t x D3 T k i y - ∫ y, refRow ν t x D3 T k i y ∂(ν : Measure ℝ)) hε₂ w
  simp only at h4
  rw [sum_sub_distrib] at h4
  -- second-order block part
  have hWq : ∀ j l, 0 ≤ ILWq T A t Cb ω η j l := fun j l => by
    unfold ILWq; split_ifs
    · have := pairW_nonneg A (by linarith : (0:ℝ) ≤ 16 * Cb) (s := t) j l
      positivity
    · exact le_rfl
  have h5 : η / 2 * (ω ^ 2 * ∑ j ∈ T, ∑ l ∈ T,
      qEntry ν (resample x w) A s₁ j l * pairW A t (16 * Cb) j l) ≤
      (qRQ x (ILWq T A t Cb ω η)).eval w +
        ∑ j, ∑ l, ILWq T A t Cb ω η j l * (3 * qConst ν x A s₁ B j l) := by
    rw [qRQ_eval x _ hWq, ← sum_add_distrib]
    have e : η / 2 * (ω ^ 2 * ∑ j ∈ T, ∑ l ∈ T,
        qEntry ν (resample x w) A s₁ j l * pairW A t (16 * Cb) j l) =
        ∑ j, ∑ l, ILWq T A t Cb ω η j l * qEntry ν (resample x w) A s₁ j l := by
      rw [mul_sum, mul_sum, ← sum_univ_ite_mem]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, mul_sum]
      split_ifs with hj
      · rw [← sum_univ_ite_mem]
        refine sum_congr rfl fun l _ => ?_
        unfold ILWq
        by_cases hl : l ∈ T
        · rw [if_pos hl, if_pos ⟨hj, hl⟩]; ring
        · rw [if_neg hl, if_neg (fun h => hl h.2)]; ring
      · symm
        refine sum_eq_zero fun l _ => ?_
        unfold ILWq
        rw [if_neg (fun h => hj h.1)]; ring
    rw [e]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    by_cases hjl : j ∈ T ∧ l ∈ T
    · have hq := hqe j hjl.1 l hjl.2
      rw [qMaj_rows] at hq
      have := mul_le_mul_of_nonneg_left hq (hWq j l)
      linarith
    · unfold ILWq; rw [if_neg hjl]; simp
  -- deletions
  have hWd : ∀ d, 0 ≤ ILWd ν x t B k T D3 d := fun d => by
    unfold ILWd; split_ifs
    · exact delWeight_nonneg T k _ (fun J => refMaj_nonneg ν t hB x D3 J) d
    · exact le_rfl
  have h6 : ∑ d ∈ T, (if d ∉ kfSel c₀ c₁ x (resample x w) then 1 else 0) *
      delWeight T k (refMaj ν t B x D3) d ≤
      (delSumRQ x c₀ (ILWd ν x t B k T D3)).eval w +
        ∑ d, ILWd ν x t B k T D3 d * (if x ∈ omittedColumn c₁ d then 1 else 0) := by
    rw [delSumRQ_eval x c₀ _ hWd, ← sum_add_distrib, ← sum_univ_ite_mem]
    refine sum_le_sum fun d _ => ?_
    have hk := kf_del_le x c₀ c₁ d w hh
    unfold ILWd
    by_cases hd : d ∈ T
    · rw [if_pos hd, if_pos hd]
      have hw0 := delWeight_nonneg T k _ (fun J => refMaj_nonneg ν t hB x D3 J) d
      have := mul_le_mul_of_nonneg_right hk hw0
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [if_neg hd, if_neg hd]; simp
  have h1' : (∑ j, ∑ l, |H j l| * w3Ent x w j l) / 2 ≤ (covEntRQ x H).eval w := h1
  unfold ILconst
  linarith [h1', h2, h3, h4, h5, h6, e2]

end Assembled

end Section811
end OrdinaryWildThreeHalves
