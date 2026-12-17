/-
  The extra-deletion field `XD = blockXD + XDfun` as constant plus bundled row-quadratic width on
  good weights.
-/
import SelfNormalized.Section814E1RQ

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

theorem delPrice_nonneg (A : Matrix (Fin p) (Fin p) ℝ) {s₀ E ω Cb : ℝ} (hE : 0 ≤ E) (hω : 0 ≤ ω)
    (hCb : 0 ≤ Cb) (d : Fin p) : 0 ≤ delPrice A s₀ E ω Cb d := by
  unfold delPrice
  have := blockSum_nonneg A (by linarith : (0:ℝ) ≤ 8 * Cb) (s := s₀)
    ((univ : Finset (Fin p)).powerset.filter (fun J => d ∈ J))
  have : 0 ≤ (standardArray p).real {g | s₀ < correlatedObservation A g d} := measureReal_nonneg
  positivity

/-- Weights of the quadratic part of `blockXD`. -/
def XDWq (T : Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ) (s₀ Cb ω : ℝ) (j l : Fin p) : ℝ :=
  if j ∈ T ∧ l ∈ T then 2 * (ω ^ 2 * pairW A s₀ (16 * Cb) j l) else 0

theorem XDWq_nonneg (T : Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ) (s₀ : ℝ) {Cb : ℝ} (ω : ℝ)
    (hCb : 0 ≤ Cb) (j l : Fin p) : 0 ≤ XDWq T A s₀ Cb ω j l := by
  unfold XDWq; split_ifs
  · have := pairW_nonneg A (by linarith : (0:ℝ) ≤ 16 * Cb) (s := s₀) j l
    positivity
  · exact le_rfl

open scoped Classical in
/-- Deterministic part of `XD`. -/
def XDconst (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c₁ : ℝ) (T : Finset (Fin p))
    (A : Matrix (Fin p) (Fin p) ℝ) (s₀ s₁ E ω Cb B : ℝ) (q : Fin p → ℝ) : ℝ :=
  ∑ d, delPrice A s₀ E ω Cb d * (if x ∈ omittedColumn c₁ d then 1 else 0) +
    ∑ j, ∑ l, XDWq T A s₀ Cb ω j l * (3 * qConst ν x A s₁ B j l) +
    ∑ d, (omittedColumn c₁ d).indicator (fun _ => (1 : ℝ)) x * q d

/-- Random part of `XD`. -/
def XDrq (x : Rows n p) (c₀ : ℝ) (T : Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ)
    (s₀ E ω Cb : ℝ) : RQ n :=
  (delSumRQ x c₀ (delPrice A s₀ E ω Cb)).add (qRQ x (XDWq T A s₀ Cb ω))

theorem XDrq_good {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (x : Rows n p)
    (c₀ : ℝ) (T : Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ) (s₀ : ℝ) {E ω Cb : ℝ}
    (hE : 0 ≤ E) (hω : 0 ≤ ω) (hCb : 0 ≤ Cb) (hh : 0 < cutH n p) :
    (XDrq x c₀ T A s₀ E ω Cb).Good ν :=
  (delSumRQ_good weights x c₀ _ (delPrice_nonneg A hE hω hCb) hh).add (qRQ_good weights x _)

/-- **`XD ≤ XDconst + XDrq` on good weights.** -/
theorem XD_le_rq (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c₀ c₁ : ℝ) (T : Finset (Fin p))
    (A : Matrix (Fin p) (Fin p) ℝ) (s₀ s₁ : ℝ) {E ω Cb : ℝ} (B : ℝ) (hE : 0 ≤ E) (hω : 0 ≤ ω)
    (hCb : 0 ≤ Cb) (hh : 0 < cutH n p) {bad : Set (Vec n)} {q : Fin p → ℝ}
    (hT : ColTailEnv ν x s₀ bad q) {w : Vec n} (hw : w ∉ bad)
    (hqe : ∀ j ∈ T, ∀ l ∈ T, qEntry ν (resample x w) A s₁ j l ≤ qMaj ν x A s₁ B j l w) :
    blockXD ν x (kfSel c₀ c₁ x) A T s₀ s₁ E ω Cb w + XDfun ν c₁ x s₀ w ≤
      XDconst ν x c₁ T A s₀ s₁ E ω Cb B q + (XDrq x c₀ T A s₀ E ω Cb).eval w := by
  classical
  unfold XDrq XDconst blockXD
  rw [RQ.eval_add, delSumRQ_eval x c₀ _ (delPrice_nonneg A hE hω hCb), qRQ_eval x _
    (XDWq_nonneg T A s₀ ω hCb)]
  have hXD := XDfun_le_env ν x c₁ s₀ hT hw
  -- deletions
  have h1 : ∑ d ∈ univ.filter (fun d => d ∉ kfSel c₀ c₁ x (resample x w)),
      delPrice A s₀ E ω Cb d ≤
      ∑ d, delPrice A s₀ E ω Cb d * (delRQ x c₀ d).eval w +
        ∑ d, delPrice A s₀ E ω Cb d * (if x ∈ omittedColumn c₁ d then 1 else 0) := by
    rw [Finset.sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    have hk := kf_del_le x c₀ c₁ d w hh
    have h0 := delPrice_nonneg A hE hω hCb (s₀ := s₀) d
    have hR0 : 0 ≤ (delRQ x c₀ d).eval w :=
      le_trans (by split_ifs <;> norm_num) (omitted_resample_le x c₀ d w hh)
    have hm0 : 0 ≤ (if x ∈ omittedColumn c₁ d then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    by_cases hd : d ∉ kfSel c₀ c₁ x (resample x w)
    · rw [if_pos hd] at hk ⊢
      have := mul_le_mul_of_nonneg_left hk h0
      linarith
    · rw [if_neg hd]
      have := mul_nonneg h0 hR0
      have := mul_nonneg h0 hm0
      linarith
  -- quadratic form
  have h2 : 2 * (ω ^ 2 * ∑ j ∈ T, ∑ l ∈ T,
      qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l) ≤
      ∑ j, ∑ l, XDWq T A s₀ Cb ω j l * ∑ u, qCoef n u * (∑ i, qG x j l u i (w i)) ^ 2 +
        ∑ j, ∑ l, XDWq T A s₀ Cb ω j l * (3 * qConst ν x A s₁ B j l) := by
    have hW := XDWq_nonneg T A s₀ ω hCb
    rw [← sum_add_distrib]
    have e : 2 * (ω ^ 2 * ∑ j ∈ T, ∑ l ∈ T,
        qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l) =
        ∑ j, ∑ l, XDWq T A s₀ Cb ω j l * qEntry ν (resample x w) A s₁ j l := by
      rw [mul_sum, mul_sum, ← sum_univ_ite_mem]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [mul_sum, mul_sum, ← sum_univ_ite_mem]
        refine sum_congr rfl fun l _ => ?_
        unfold XDWq
        by_cases hl : l ∈ T
        · rw [if_pos hl, if_pos ⟨hj, hl⟩]; ring
        · rw [if_neg hl, if_neg (fun h => hl h.2)]; ring
      · symm
        refine sum_eq_zero fun l _ => ?_
        unfold XDWq
        rw [if_neg (fun h => hj h.1)]; ring
    rw [e]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    by_cases hjl : j ∈ T ∧ l ∈ T
    · have hq := hqe j hjl.1 l hjl.2
      rw [qMaj_rows] at hq
      have := mul_le_mul_of_nonneg_left hq (hW j l)
      linarith
    · unfold XDWq; rw [if_neg hjl]; simp
  linarith

end Section811
end OrdinaryWildThreeHalves
