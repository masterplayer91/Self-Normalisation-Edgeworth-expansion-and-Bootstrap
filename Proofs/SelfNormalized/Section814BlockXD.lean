/-
  The mean channel of the blockwise comparison. The w-dependent parts of the block error
  (deleted-column Gaussian mass, the second-order quadratic form in the lift perturbation, and the
  deleted-block tail) are majorized, uniformly over the levels `s ∈ [s₀, s₁]`, by one function
  `blockXD` of the multipliers, which is measurable and bounded.
-/
import SelfNormalized.Section814InnerOfData

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- Third-order cross sum of the unit columns. -/
def cubX (y : Rows n p) (j l : Fin p) : ℝ :=
  ∑ i, (colA y j i * colA y l i ^ 2 + colA y j i ^ 2 * colA y l i)

/-- Fourth-order cross sum of the unit columns. -/
def quaY (y : Rows n p) (j l : Fin p) : ℝ := ∑ i, colA y j i ^ 2 * colA y l i ^ 2

theorem colA_sq_eq (y : Rows n p) (a : Fin p) (i : Fin n) :
    colA y a i ^ 2 = dev y i a ^ 2 / ∑ k, dev y k a ^ 2 := by
  unfold colA
  rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- **Exact split of the lift covariance.** -/
theorem liftCovG_splitC (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (j l : Fin p) :
    liftCovG ν y s j l = corrS y j l - s / 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * cubX y j l +
      s ^ 2 / 4 * ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * quaY y j l := by
  have hA : ∀ a i, liftA y (id : Fin p → Fin p) a i = colA y a i := fun a i => rfl
  have hR : ∀ a i, liftR y (id : Fin p → Fin p) s a i = -(s / 2) * colA y a i ^ 2 := fun a i => by
    rw [colA_sq_eq]; unfold liftR; simp only [id]; ring
  unfold liftCovG liftCov corrS cubX quaY
  simp only [hA, hR, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Entry square of the lift perturbation, uniformly for `|s| ≤ s₁`. -/
theorem liftDelta_sq_le (ν : ProbabilityMeasure ℝ) (y : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ)
    {s s₁ : ℝ} (hs : |s| ≤ s₁) (j l : Fin p) :
    (liftCovG ν y s j l - ∑ a, A j a * A l a) ^ 2 ≤
      3 * ((corrS y j l - ∑ a, A j a * A l a) ^ 2 +
        s₁ ^ 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 * cubX y j l ^ 2 / 4 +
        s₁ ^ 4 * ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) ^ 2 * quaY y j l ^ 2 / 16) := by
  rw [liftCovG_splitC]
  set m3 := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  set m4 := ∫ w, w ^ 4 ∂(ν : Measure ℝ)
  set a := corrS y j l - ∑ a, A j a * A l a
  set b := s / 2 * m3 * cubX y j l
  set c := s ^ 2 / 4 * (m4 - 1) * quaY y j l
  have e : corrS y j l - b + c - ∑ a, A j a * A l a = a - b + c := by ring
  rw [e]
  have h3 : (a - b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a - c), sq_nonneg (b + c)]
  have hs2 : s ^ 2 ≤ s₁ ^ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le hs) (le_of_abs_le hs); exact this
  have hs4 : s ^ 4 ≤ s₁ ^ 4 := by
    have e1 : s ^ 4 = (s ^ 2) ^ 2 := by ring
    have e2 : s₁ ^ 4 = (s₁ ^ 2) ^ 2 := by ring
    rw [e1, e2]; exact pow_le_pow_left₀ (sq_nonneg s) hs2 2
  have hb : b ^ 2 ≤ s₁ ^ 2 * m3 ^ 2 * cubX y j l ^ 2 / 4 := by
    have : b ^ 2 = s ^ 2 * (m3 ^ 2 * cubX y j l ^ 2) / 4 := by simp only [b]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hs2 (by positivity : (0 : ℝ) ≤ m3 ^ 2 * cubX y j l ^ 2)
    linarith
  have hc : c ^ 2 ≤ s₁ ^ 4 * (m4 - 1) ^ 2 * quaY y j l ^ 2 / 16 := by
    have : c ^ 2 = s ^ 4 * ((m4 - 1) ^ 2 * quaY y j l ^ 2) / 16 := by simp only [c]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hs4 (by positivity : (0 : ℝ) ≤ (m4 - 1) ^ 2 * quaY y j l ^ 2)
    linarith
  exact h3.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hb) hc) (by norm_num))

/-! ### Monotonicity in the level -/

theorem blockG_anti (A : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) {s₀ s : ℝ}
    (h : s₀ ≤ s) : blockG A J s ≤ blockG A J s₀ := by
  haveI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  unfold blockG maskMass
  rw [if_pos (subset_univ J), if_pos (subset_univ J)]
  exact measureReal_mono (fun g hg j hj => h.trans_lt (hg j hj))

theorem blockSum_anti (A : Matrix (Fin p) (Fin p) ℝ) {z s₀ s : ℝ} (hz : 0 ≤ z) (h : s₀ ≤ s)
    (𝒥 : Finset (Finset (Fin p))) : blockSum A s z 𝒥 ≤ blockSum A s₀ z 𝒥 :=
  Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (blockG_anti A J h) (pow_nonneg hz _)

theorem pairW_anti (A : Matrix (Fin p) (Fin p) ℝ) {z s₀ s : ℝ} (hz : 0 ≤ z) (h : s₀ ≤ s)
    (j l : Fin p) : pairW A s z j l ≤ pairW A s₀ z j l := blockSum_anti A hz h _

theorem blockSum_nonneg (A : Matrix (Fin p) (Fin p) ℝ) {z s : ℝ} (hz : 0 ≤ z)
    (𝒥 : Finset (Finset (Fin p))) : 0 ≤ blockSum A s z 𝒥 :=
  Finset.sum_nonneg fun J _ => mul_nonneg (pow_nonneg hz _) (blockG_nonneg A J s)

theorem pairW_nonneg (A : Matrix (Fin p) (Fin p) ℝ) {z s : ℝ} (hz : 0 ≤ z) (j l : Fin p) :
    0 ≤ pairW A s z j l :=
  blockSum_nonneg A hz _

theorem blockSum_nonneg' (A : Matrix (Fin p) (Fin p) ℝ) {z s : ℝ} (hz : 0 ≤ z)
    (𝒥 : Finset (Finset (Fin p))) : 0 ≤ blockSum A s z 𝒥 :=
  Finset.sum_nonneg fun J _ => mul_nonneg (pow_nonneg hz _) (blockG_nonneg A J s)

theorem gaussTail_anti (A : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) {s₀ s : ℝ} (h : s₀ ≤ s) :
    (standardArray p).real {g | s < correlatedObservation A g j} ≤
      (standardArray p).real {g | s₀ < correlatedObservation A g j} := by
  haveI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  exact measureReal_mono (fun g hg => h.trans_lt hg)

/-! ### The mean-channel function -/

/-- Per-column price of a deleted column: its Gaussian exceedance and its block tail. -/
def delPrice (A : Matrix (Fin p) (Fin p) ℝ) (s₀ E ω Cb : ℝ) (d : Fin p) : ℝ :=
  (standardArray p).real {g | s₀ < correlatedObservation A g d} +
    E * ω * blockSum A s₀ (8 * Cb) ((univ : Finset (Fin p)).powerset.filter (fun J => d ∈ J))

/-- Squared entry majorant of the lift perturbation. -/
def qEntry (ν : ProbabilityMeasure ℝ) (y : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ) (s₁ : ℝ)
    (j l : Fin p) : ℝ :=
  3 * ((corrS y j l - ∑ a, A j a * A l a) ^ 2 +
    s₁ ^ 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 * cubX y j l ^ 2 / 4 +
    s₁ ^ 4 * ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) ^ 2 * quaY y j l ^ 2 / 16)

theorem qEntry_nonneg (ν : ProbabilityMeasure ℝ) (y : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ)
    (s₁ : ℝ) (j l : Fin p) : 0 ≤ qEntry ν y A s₁ j l := by unfold qEntry; positivity

/-- **The block mean-channel function** of the multipliers. -/
def blockXD (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c : Rows n p → Finset (Fin p))
    (A : Matrix (Fin p) (Fin p) ℝ) (T : Finset (Fin p)) (s₀ s₁ E ω Cb : ℝ) (w : Vec n) : ℝ :=
  (∑ d ∈ univ.filter (fun d => d ∉ c (resample x w)), delPrice A s₀ E ω Cb d) +
    2 * (ω ^ 2 * ∑ j ∈ T, ∑ l ∈ T, qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l)

/-- **Pointwise majorization.** For every level `s ∈ [s₀, s₁]` and kept set `c(resample x w) ⊆ T`,
the deleted Gaussian mass, the second-order quadratic form and the deleted-block tail are at most
`blockXD`. -/
theorem blockXD_ge (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c : Rows n p → Finset (Fin p))
    (A : Matrix (Fin p) (Fin p) ℝ) (T : Finset (Fin p)) {s₀ s₁ E ω Cb : ℝ} (w : Vec n)
    (hT : c (resample x w) ⊆ T) (hω : 0 ≤ ω) (hCb : 0 ≤ Cb) {s E' : ℝ} (h0 : s₀ ≤ s)
    (h1 : |s| ≤ s₁) (hE : E' ≤ E) (hE' : 0 ≤ E') :
    (∑ j ∈ univ.filter (fun j => j ∉ c (resample x w)),
        (standardArray p).real {g | s < correlatedObservation A g j}) +
      2 * (ω ^ 2 * ∑ j ∈ c (resample x w), ∑ l ∈ c (resample x w),
        liftDelta ν (resample x w) A s j l ^ 2 * pairW A s (16 * Cb) j l) +
      E' * ω * blockSum A s (8 * Cb)
        ((univ : Finset (Fin p)).powerset.filter (fun J => ¬ J ⊆ c (resample x w))) ≤
      blockXD ν x c A T s₀ s₁ E ω Cb w := by
  classical
  set S := c (resample x w)
  have h8 : (0 : ℝ) ≤ 8 * Cb := by positivity
  have h16 : (0 : ℝ) ≤ 16 * Cb := by positivity
  -- deleted tail
  have hdel := blockSum_deleted_le A (s := s) h8 S
  have htail : E' * ω * blockSum A s (8 * Cb)
      ((univ : Finset (Fin p)).powerset.filter (fun J => ¬ J ⊆ S)) ≤
      ∑ d ∈ univ.filter (fun d => d ∉ S), E * ω * blockSum A s₀ (8 * Cb)
        ((univ : Finset (Fin p)).powerset.filter (fun J => d ∈ J)) := by
    rw [← Finset.mul_sum]
    have hEω : E' * ω ≤ E * ω := mul_le_mul_of_nonneg_right hE hω
    have hb0 := blockSum_nonneg A (s := s) h8
      ((univ : Finset (Fin p)).powerset.filter (fun J => ¬ J ⊆ S))
    have hmono : ∑ d ∈ univ.filter (fun d => d ∉ S),
        blockSum A s (8 * Cb) ((univ : Finset (Fin p)).powerset.filter (fun J => d ∈ J)) ≤
        ∑ d ∈ univ.filter (fun d => d ∉ S),
        blockSum A s₀ (8 * Cb) ((univ : Finset (Fin p)).powerset.filter (fun J => d ∈ J)) :=
      Finset.sum_le_sum fun d _ => blockSum_anti A h8 h0 _
    calc E' * ω * blockSum A s (8 * Cb) _ ≤ E * ω * blockSum A s (8 * Cb)
          ((univ : Finset (Fin p)).powerset.filter (fun J => ¬ J ⊆ S)) :=
          mul_le_mul_of_nonneg_right hEω hb0
      _ ≤ E * ω * _ := mul_le_mul_of_nonneg_left (hdel.trans hmono) (mul_nonneg (hE'.trans hE) hω)
  -- Gaussian deleted mass
  have hg : (∑ j ∈ univ.filter (fun j => j ∉ S),
      (standardArray p).real {g | s < correlatedObservation A g j}) ≤
      ∑ j ∈ univ.filter (fun j => j ∉ S),
        (standardArray p).real {g | s₀ < correlatedObservation A g j} :=
    Finset.sum_le_sum fun j _ => gaussTail_anti A j h0
  -- quadratic form
  have hq : ∑ j ∈ S, ∑ l ∈ S, liftDelta ν (resample x w) A s j l ^ 2 * pairW A s (16 * Cb) j l ≤
      ∑ j ∈ T, ∑ l ∈ T, qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l := by
    have step : ∀ j l, liftDelta ν (resample x w) A s j l ^ 2 * pairW A s (16 * Cb) j l ≤
        qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l := fun j l =>
      mul_le_mul (liftDelta_sq_le ν (resample x w) A h1 j l) (pairW_anti A h16 h0 j l)
        (pairW_nonneg A h16 j l) (qEntry_nonneg ν _ A s₁ j l)
    have hnn : ∀ j l, 0 ≤ qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l :=
      fun j l => mul_nonneg (qEntry_nonneg ν _ A s₁ j l) (pairW_nonneg A h16 j l)
    calc _ ≤ ∑ j ∈ S, ∑ l ∈ S, qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => step j l
      _ ≤ ∑ j ∈ S, ∑ l ∈ T, qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg hT
            fun l _ _ => hnn j l
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hT fun j _ _ =>
          Finset.sum_nonneg fun l _ => hnn j l
  have hq2 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ ω ^ 2)
  unfold blockXD delPrice
  rw [Finset.sum_add_distrib]
  linarith

/-! ### Boundedness, measurability and the mean -/

theorem colA_sum_sq_le_one (y : Rows n p) (j : Fin p) : ∑ i, colA y j i ^ 2 ≤ 1 := by
  simp only [colA_sq_eq, ← Finset.sum_div]
  exact div_self_le_one _

theorem colA_sq_le_one' (y : Rows n p) (j : Fin p) (i : Fin n) : colA y j i ^ 2 ≤ 1 :=
  (Finset.single_le_sum (fun k _ => sq_nonneg (colA y j k)) (Finset.mem_univ i)).trans
    (colA_sum_sq_le_one y j)

theorem colA_abs_le_one (y : Rows n p) (j : Fin p) (i : Fin n) : |colA y j i| ≤ 1 := by
  have h := colA_sq_le_one' y j i
  rw [← sq_abs] at h
  nlinarith [abs_nonneg (colA y j i)]

theorem corrS_abs_le_one' (y : Rows n p) (j l : Fin p) : |corrS y j l| ≤ 1 := by
  unfold corrS
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 := colA_sum_sq_le_one y j
  have h2 := colA_sum_sq_le_one y l
  calc ∑ i, |colA y j i * colA y l i| ≤ ∑ i, (colA y j i ^ 2 + colA y l i ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          nlinarith [sq_nonneg (|colA y j i| - |colA y l i|), sq_abs (colA y j i),
            sq_abs (colA y l i)]
    _ = ((∑ i, colA y j i ^ 2) + ∑ i, colA y l i ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ 1 := by linarith

theorem cubX_abs_le (y : Rows n p) (j l : Fin p) : |cubX y j l| ≤ 2 := by
  unfold cubX
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 := colA_sum_sq_le_one y j
  have h2 := colA_sum_sq_le_one y l
  calc ∑ i, |colA y j i * colA y l i ^ 2 + colA y j i ^ 2 * colA y l i|
      ≤ ∑ i, (colA y l i ^ 2 + colA y j i ^ 2) := Finset.sum_le_sum fun i _ => by
        have a1 := colA_abs_le_one y j i
        have a2 := colA_abs_le_one y l i
        refine (abs_add _ _).trans ?_
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        have b1 : |colA y j i| * |colA y l i| ^ 2 ≤ |colA y l i| ^ 2 :=
          mul_le_of_le_one_left (by positivity) a1
        have b2 : |colA y j i| ^ 2 * |colA y l i| ≤ |colA y j i| ^ 2 :=
          mul_le_of_le_one_right (by positivity) a2
        simp only [sq_abs] at b1 b2 ⊢
        linarith
    _ = (∑ i, colA y l i ^ 2) + ∑ i, colA y j i ^ 2 := Finset.sum_add_distrib
    _ ≤ 2 := by linarith

theorem quaY_abs_le (y : Rows n p) (j l : Fin p) : |quaY y j l| ≤ 1 := by
  unfold quaY
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)]
  calc ∑ i, colA y j i ^ 2 * colA y l i ^ 2 ≤ ∑ i, colA y j i ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_right (sq_nonneg _) (colA_sq_le_one' y l i)
    _ ≤ 1 := colA_sum_sq_le_one y j

/-- A uniform bound for the squared entry majorant. -/
def qBound (ν : ProbabilityMeasure ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (s₁ : ℝ) (j l : Fin p) : ℝ :=
  3 * ((1 + |∑ a, A j a * A l a|) ^ 2 + s₁ ^ 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 +
    s₁ ^ 4 * ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) ^ 2 / 16)

theorem qEntry_le (ν : ProbabilityMeasure ℝ) (y : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ)
    (s₁ : ℝ) (j l : Fin p) : qEntry ν y A s₁ j l ≤ qBound ν A s₁ j l := by
  unfold qEntry qBound
  set c := ∑ a, A j a * A l a
  have h1 : (corrS y j l - c) ^ 2 ≤ (1 + |c|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (by linarith [corrS_abs_le_one' y j l])) 2
  have h2 : cubX y j l ^ 2 ≤ 4 := by
    rw [← sq_abs]; nlinarith [cubX_abs_le y j l, abs_nonneg (cubX y j l)]
  have h3 : quaY y j l ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [quaY_abs_le y j l, abs_nonneg (quaY y j l)]
  have k2 := mul_le_mul_of_nonneg_left h2
    (by positivity : (0 : ℝ) ≤ s₁ ^ 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
  have k3 := mul_le_mul_of_nonneg_left h3
    (by positivity : (0 : ℝ) ≤ s₁ ^ 4 * ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) ^ 2)
  nlinarith

theorem qEntry_measurable (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (A : Matrix (Fin p) (Fin p) ℝ) (s₁ : ℝ) (j l : Fin p) :
    Measurable (fun w : Vec n => qEntry ν (resample x w) A s₁ j l) := by
  unfold qEntry corrS cubX quaY colA dev resample; fun_prop

theorem qEntry_integrable (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (A : Matrix (Fin p) (Fin p) ℝ) (s₁ : ℝ) (j l : Fin p) :
    Integrable (fun w : Vec n => qEntry ν (resample x w) A s₁ j l) (sample ν n) :=
  (integrable_const (qBound ν A s₁ j l)).mono' (qEntry_measurable ν x A s₁ j l).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (qEntry_nonneg ν _ A s₁ j l)]
      exact qEntry_le ν _ A s₁ j l)

theorem delInd_integrable (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (c : Rows n p → Finset (Fin p)) (hcm : ∀ d, MeasurableSet {w : Vec n | d ∉ c (resample x w)})
    (d : Fin p) (q : ℝ) :
    Integrable (fun w : Vec n => if d ∉ c (resample x w) then q else 0) (sample ν n) := by
  have : (fun w : Vec n => if d ∉ c (resample x w) then q else 0) =
      {w : Vec n | d ∉ c (resample x w)}.indicator (fun _ => q) := by
    ext w; simp only [Set.indicator, Set.mem_setOf_eq]
  rw [this]
  exact (integrable_const q).indicator (hcm d)

/-- **Mean of the block mean-channel function.** -/
theorem blockXD_integral (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (c : Rows n p → Finset (Fin p)) (hcm : ∀ d, MeasurableSet {w : Vec n | d ∉ c (resample x w)})
    (A : Matrix (Fin p) (Fin p) ℝ) (T : Finset (Fin p)) (s₀ s₁ E ω Cb : ℝ) :
    Integrable (blockXD ν x c A T s₀ s₁ E ω Cb) (sample ν n) ∧
    ∫ w, blockXD ν x c A T s₀ s₁ E ω Cb w ∂(sample ν n) =
      (∑ d, delPrice A s₀ E ω Cb d * (sample ν n).real {w | d ∉ c (resample x w)}) +
        2 * (ω ^ 2 * ∑ j ∈ T, ∑ l ∈ T,
          (∫ w, qEntry ν (resample x w) A s₁ j l ∂(sample ν n)) * pairW A s₀ (16 * Cb) j l) := by
  classical
  have e : blockXD ν x c A T s₀ s₁ E ω Cb = fun w =>
      (∑ d, if d ∉ c (resample x w) then delPrice A s₀ E ω Cb d else 0) +
        2 * (ω ^ 2 * ∑ j ∈ T, ∑ l ∈ T,
          qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l) := by
    ext w; unfold blockXD; rw [Finset.sum_filter]
  have hI1 : ∀ d, Integrable (fun w : Vec n => if d ∉ c (resample x w) then
      delPrice A s₀ E ω Cb d else 0) (sample ν n) := fun d => delInd_integrable ν x c hcm d _
  have hI2 : ∀ j l, Integrable (fun w : Vec n =>
      qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l) (sample ν n) :=
    fun j l => (qEntry_integrable ν x A s₁ j l).mul_const _
  have hS1 : Integrable (fun w : Vec n => ∑ d, if d ∉ c (resample x w) then
      delPrice A s₀ E ω Cb d else 0) (sample ν n) := integrable_finset_sum _ fun d _ => hI1 d
  have hS2 : Integrable (fun w : Vec n => ∑ j ∈ T, ∑ l ∈ T,
      qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l) (sample ν n) :=
    integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun l _ => hI2 j l
  refine ⟨?_, ?_⟩
  · rw [e]; exact hS1.add ((hS2.const_mul (ω ^ 2)).const_mul 2)
  · rw [e, integral_add hS1 ((hS2.const_mul (ω ^ 2)).const_mul 2), integral_const_mul,
      integral_const_mul, integral_finset_sum _ fun d _ => hI1 d,
      integral_finset_sum _ fun j _ => integrable_finset_sum _ fun l _ => hI2 j l]
    congr 1
    · refine Finset.sum_congr rfl fun d _ => ?_
      have : (fun w : Vec n => if d ∉ c (resample x w) then delPrice A s₀ E ω Cb d else 0) =
          {w : Vec n | d ∉ c (resample x w)}.indicator (fun _ => delPrice A s₀ E ω Cb d) := by
        ext w; simp only [Set.indicator, Set.mem_setOf_eq]
      rw [this, integral_indicator (hcm d), setIntegral_const, smul_eq_mul, mul_comm]
    · congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finset_sum _ fun l _ => hI2 j l]
      exact Finset.sum_congr rfl fun l _ => integral_mul_const _ _

/-- **High-level block sums are negligible**: both first-order block terms that stay in the
deterministic channel are at most `2 (8Cb/z)^{k+1}` times the block mgf. -/
theorem blockTop_le {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {K Cb z η s₀ s : ℝ}
    (hunit : ∀ j, ∑ l, A j l ^ 2 = 1)
    (hspec : ∀ u : Fin (m + 1) → ℝ, ∑ l, (∑ j, u j * A j l) ^ 2 ≤ K * ∑ j, u j ^ 2)
    (Kp : 0 < K) (hCb : 0 ≤ Cb) (zp : 0 < z) (hz : 8 * Cb ≤ z) (ep : 0 < η)
    (central : η ≤ (standardArray (m + 1)).real {g | ∀ j, correlatedObservation A g j ≤ s₀})
    (h0 : s₀ ≤ s) (k : ℕ) :
    blockSum A s (8 * Cb) ((univ : Finset (Fin (m + 1))).powersetCard (k + 1)) +
      blockSum A s (8 * Cb)
        ((univ : Finset (Fin (m + 1))).powerset.filter (fun J => k + 1 < J.card)) ≤
      2 * ((8 * Cb / z) ^ (k + 1) * mgfPrice K z η) := by
  haveI : IsProbabilityMeasure (standardArray (m + 1)) := Measure.pi.instIsProbabilityMeasure _
  have h8 : (0 : ℝ) ≤ 8 * Cb := by positivity
  have hc : η ≤ (standardArray (m + 1)).real {g | ∀ j, correlatedObservation A g j ≤ s} :=
    central.trans (measureReal_mono fun g hg j => (hg j).trans h0)
  have hall := blockSum_all_le A hunit hspec Kp zp.le ep hc
  have hq : 0 ≤ (8 * Cb / z) ^ (k + 1) := pow_nonneg (div_nonneg h8 zp.le) _
  have h1 := blockSum_large_le A h8 zp hz (k + 1)
    ((univ : Finset (Fin (m + 1))).powersetCard (k + 1))
    (fun J hJ => (Finset.mem_powersetCard.1 hJ).2.ge) (s := s)
  have h2 := blockSum_large_le A h8 zp hz (k + 1)
    ((univ : Finset (Fin (m + 1))).powerset.filter (fun J => k + 1 < J.card))
    (fun J hJ => (Finset.mem_filter.1 hJ).2.le) (s := s)
  have h3 := mul_le_mul_of_nonneg_left hall hq
  linarith

end Section811
end OrdinaryWildThreeHalves
