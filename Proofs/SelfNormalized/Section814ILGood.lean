/-
  Goodness (measurable, nonnegative, support-bounded rows) of the assembled inner width `ILrq`.
-/
import SelfNormalized.Section814ILToRQ

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

theorem covF_cont (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (Reg : Finset (Fin p)) (i : Fin n) : Continuous (fun y => covF ν x t H Reg i y) := by
  unfold covF XrefRow YrefRow
  refine continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun l _ => ?_
  split_ifs <;> fun_prop

theorem refRow_cont (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ)
    (i : Fin n) : Continuous (fun y => refRow ν s x D3 T k i y) := by
  unfold refRow corrSum cubRow refA refB
  refine continuous_finset_sum _ fun r _ => Continuous.mul continuous_const
    (continuous_finset_sum _ fun J _ => ?_)
  split_ifs
  · refine (continuous_finset_sum _ fun e _ => Continuous.mul continuous_const
      (continuous_finset_sum _ fun ι _ => Continuous.mul
        (continuous_finset_prod _ fun q _ => ?_) continuous_const))
    split_ifs <;> fun_prop
  · fun_prop

@[fun_prop] theorem eRow_cont (x : Rows n p) (j l : Fin p) (i : Fin n) :
    Continuous (eRow x j l i) := by unfold eRow; fun_prop
@[fun_prop] theorem lRow_cont (x : Rows n p) (j : Fin p) (i : Fin n) :
    Continuous (lRow x j i) := by unfold lRow; fun_prop
@[fun_prop] theorem qRow_cont (x : Rows n p) (j : Fin p) (i : Fin n) :
    Continuous (qRow x j i) := by unfold qRow; fun_prop
@[fun_prop] theorem crossRow_cont (x : Rows n p) (j l : Fin p) (i : Fin n) :
    Continuous (crossRow x j l i) := by unfold crossRow; fun_prop

theorem hit_measurable (t d : ℝ) : Measurable (fun y : ℝ => hit t (y * d)) := by
  unfold hit
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
    measurable_const

theorem middle_measurable (n : ℕ) (t₀ t₁ d : ℝ) :
    Measurable (fun y : ℝ => middle n t₀ t₁ (y * d)) := by
  unfold middle
  have hm : Measurable (fun a : ℝ => |a * d|) := by fun_prop
  exact Measurable.ite (show MeasurableSet {a : ℝ | t₀ < |a * d| ∧ |a * d| ≤ t₁} from
    (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const))
    (by fun_prop) measurable_const

theorem hit_le_one (t x : ℝ) : hit t x ≤ 1 := by unfold hit; split_ifs <;> norm_num

theorem middle_le (n : ℕ) (t₀ t₁ x : ℝ) : middle n t₀ t₁ x ≤ x ^ 2 / n := by
  unfold middle; split_ifs
  · exact le_rfl
  · positivity

theorem covEntRQ_good {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (x : Rows n p) (H : Matrix (Fin p) (Fin p) ℝ) : (covEntRQ x H).Good ν :=
  RQ.good_of_cont weights _ (fun i => continuous_const) (fun t i => by
    obtain ⟨a, b, q⟩ := t
    show Continuous (fun y => Real.sqrt (covWt x H (a, b, q)) * covRow x (a, b, q) i y)
    refine continuous_const.mul ?_
    fin_cases q <;> simp [covRow, eRow, lRow] <;> fun_prop) (fun i y => le_rfl)

theorem colRQ_good {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (x : Rows n p) (a b : Fin p → ℝ) {εQ εL : ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hεQ : 0 < εQ) (hεL : 0 < εL) : (colRQ x a b εQ εL).Good ν := by
  refine RQ.good_of_cont weights _ (fun i => continuous_const) (fun k i => ?_) (fun i y => ?_)
  · rcases k with t | t <;> rcases t with j | j <;>
      simp [colRQ, RQ.mk', qRow, lRow] <;> fun_prop
  · show 0 ≤ (∑ t : Fin p ⊕ Fin p, Sum.elim (fun j => 2 * a j) b t *
          Sum.elim (fun _ => εQ) (fun _ => εL) t) / 2 / n
    refine div_nonneg (div_nonneg (sum_nonneg fun t _ => ?_) (by norm_num)) (Nat.cast_nonneg _)
    rcases t with j | j
    · simp only [Sum.elim_inl]; have := ha j; positivity
    · simp only [Sum.elim_inr]; have := hb j; positivity

theorem absRQ_good {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) {ε : ℝ} (hε : 0 < ε) :
    (absRQ f ε).Good ν :=
  RQ.good_of_cont weights _ (fun i => continuous_const)
    (fun k i => (hf i).div_const _) (fun i y => by
      show 0 ≤ ε / 2 / n; positivity)

theorem qRQ_good {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (x : Rows n p) (W : Fin p → Fin p → ℝ) : (qRQ x W).Good ν :=
  RQ.good_of_cont weights _ (fun i => continuous_const) (fun t i => by
    obtain ⟨a, b, u⟩ := t
    show Continuous (fun y => Real.sqrt (W a b * qCoef n u) * qG x a b u i y)
    refine continuous_const.mul ?_
    fin_cases u <;> simp [qG, crossRow, qRow, lRow] <;> fun_prop) (fun i y => le_rfl)

theorem delSumRQ_good {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (x : Rows n p) (c₀ : ℝ) (W : Fin p → ℝ) (hW : ∀ d, 0 ≤ W d) (hh : 0 < cutH n p) :
    (delSumRQ x c₀ W).Good ν := by
  refine RQ.good_of_bdd weights _ (fun i => ?_) (fun k i => ?_) (fun i y => ?_) (fun i => ?_)
    (fun k i => ?_)
  · show Measurable (fun y => ∑ d, W d * (hit (cut2 n p c₀) (y * dev x i d) +
      middle n (cut0 n p c₀) (cut1 n p c₀) (y * dev x i d) / cutH n p))
    exact Finset.measurable_sum _ fun d _ => ((hit_measurable _ _).add
      ((middle_measurable _ _ _ _).div_const _)).const_mul _
  · obtain ⟨d, u⟩ := k
    show Measurable (fun y => Real.sqrt (W d) * (hit (cut1 n p c₀) (y * dev x i d) / 2))
    exact ((hit_measurable _ _).div_const _).const_mul _
  · show 0 ≤ ∑ d, W d * (hit (cut2 n p c₀) (y * dev x i d) +
      middle n (cut0 n p c₀) (cut1 n p c₀) (y * dev x i d) / cutH n p)
    exact sum_nonneg fun d _ => mul_nonneg (hW d) (add_nonneg (hit_nonneg _ _)
      (div_nonneg (middle_nonneg _ _ _ _) hh.le))
  · refine ⟨∑ d, W d * (1 + (B * |dev x i d|) ^ 2 / n / cutH n p), fun y hy => ?_⟩
    show |∑ d, W d * (hit (cut2 n p c₀) (y * dev x i d) +
      middle n (cut0 n p c₀) (cut1 n p c₀) (y * dev x i d) / cutH n p)| ≤ _
    rw [abs_of_nonneg (sum_nonneg fun d _ => mul_nonneg (hW d) (add_nonneg (hit_nonneg _ _)
      (div_nonneg (middle_nonneg _ _ _ _) hh.le)))]
    refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (add_le_add (hit_le_one _ _) ?_) (hW d)
    refine div_le_div_of_nonneg_right ((middle_le _ _ _ _).trans ?_) hh.le
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [mul_pow, mul_pow, ← sq_abs y, ← sq_abs (dev x i d)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy 2) (sq_nonneg _)
  · obtain ⟨d, u⟩ := k
    refine ⟨Real.sqrt (W d) * (1 / 2), fun y _ => ?_⟩
    show |Real.sqrt (W d) * (hit (cut1 n p c₀) (y * dev x i d) / 2)| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (div_nonneg (hit_nonneg _ _)
      (by norm_num))]
    exact mul_le_mul_of_nonneg_left (by linarith [hit_le_one (cut1 n p c₀) (y * dev x i d)])
      (Real.sqrt_nonneg _)

section Assembled
variable {m : ℕ}

theorem qConst_nonneg (ν : ProbabilityMeasure ℝ) (x : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ)
    (s₁ : ℝ) {B : ℝ} (j l : Fin p) : 0 ≤ qConst ν x A s₁ B j l := by
  unfold qConst
  have h4 : 0 ≤ c4 x j + c4 x l := add_nonneg (sum_nonneg fun i _ => by positivity)
    (sum_nonneg fun i _ => by positivity)
  positivity

theorem ILconst_nonneg (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (c₁ t : ℝ) (k : ℕ)
    (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Reg T : Finset (Fin (m + 1)))
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {B Cb ω η ET HT : ℝ} (s₁ : ℝ)
    {μb : Finset (Fin (m + 1)) → ℝ}
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ)
    (hB : 0 ≤ B) (hCb : 0 ≤ Cb) (hη : 0 < η) (hET : 0 ≤ ET) (hHT : 0 ≤ HT) :
    0 ≤ ILconst ν x c₁ t k H Reg T A B Cb ω s₁ η ET HT μb D3 := by
  classical
  unfold ILconst
  have h1 : 0 ≤ covCrude ν t H Reg := sum_nonneg fun j _ => sum_nonneg fun l _ => by
    split_ifs
    · exact le_rfl
    · positivity
  have h2 : 0 ≤ decErr T (highMaj ν Cb t B A x μb) k :=
    sum_nonneg fun _ _ => sum_nonneg fun J _ => by
      split_ifs
      · exact highMaj_nonneg ν hCb t B A x μb J
      · exact le_rfl
  have hWq : ∀ j l, 0 ≤ ILWq T A t Cb ω η j l := fun j l => by
    unfold ILWq; split_ifs
    · have := pairW_nonneg A (by linarith : (0:ℝ) ≤ 16 * Cb) (s := t) j l
      positivity
    · exact le_rfl
  have hWd : ∀ d, 0 ≤ ILWd ν x t B k T D3 d := fun d => by
    unfold ILWd; split_ifs
    · exact delWeight_nonneg T k _ (fun J => refMaj_nonneg ν t hB x D3 J) d
    · exact le_rfl
  have h3 : 0 ≤ ∑ j, ∑ l, ILWq T A t Cb ω η j l * (3 * qConst ν x A s₁ B j l) :=
    sum_nonneg fun j _ => sum_nonneg fun l _ =>
      mul_nonneg (hWq j l) (mul_nonneg (by norm_num) (qConst_nonneg ν x A s₁ j l))
  have h4 : 0 ≤ ∑ d, ILWd ν x t B k T D3 d * (if x ∈ omittedColumn c₁ d then (1 : ℝ) else 0) :=
    sum_nonneg fun d _ => mul_nonneg (hWd d) (by split_ifs <;> norm_num)
  have h5 : 0 ≤ 1 / (2 * η) + 1 := by positivity
  have := mul_nonneg h5 h2
  linarith

/-- **The assembled inner width is good.** -/
theorem ILrq_good {ν : ProbabilityMeasure ℝ} (weights : weightClass ν B) (x : Rows n (m + 1))
    (c₀ c₁ t : ℝ) (k : ℕ)
    (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Reg T : Finset (Fin (m + 1)))
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {Cb ω η : ℝ} (s₁ : ℝ) {ET HT μP : ℝ}
    {μb : Finset (Fin (m + 1)) → ℝ}
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ) {εQ εL ε₁ ε₂ : ℝ}
    (hB : 0 ≤ B) (hCb : 0 ≤ Cb) (hη : 0 < η) (hμP : 0 ≤ μP) (hμb : ∀ J, 0 ≤ μb J)
    (hET : 0 ≤ ET) (hHT : 0 ≤ HT)
    (hεQ : 0 < εQ) (hεL : 0 < εL) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hh : 0 < cutH n (m + 1)) :
    (ILrq ν x c₀ c₁ t k H Reg T A B Cb ω s₁ η ET HT μP μb D3 εQ εL ε₁ ε₂).Good ν := by
  classical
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
  have hWd : ∀ d, 0 ≤ ILWd ν x t B k T D3 d := fun d => by
    unfold ILWd; split_ifs
    · exact delWeight_nonneg T k _ (fun J => refMaj_nonneg ν t hB x D3 J) d
    · exact le_rfl
  unfold ILrq
  refine (((((((covEntRQ_good weights x H).add (colRQ_good weights x _ _ haρ haμ hεQ hεL)).add
    (absRQ_good weights _ (fun i => (covF_cont ν x t H Reg i).div_const _) hε₁)).add
    (absRQ_good weights _ (fun i => (refRow_cont ν x t D3 T k i).sub continuous_const) hε₂)).add
    (qRQ_good weights x _)).add (delSumRQ_good weights x c₀ _ hWd hh)).add
    (RQ.good_const ν (ILconst_nonneg ν x c₁ t k H Reg T A s₁ D3 hB hCb hη hET hHT)))

end Assembled

end Section811
end OrdinaryWildThreeHalves
