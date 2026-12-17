/-
  Bootstrap correlation against data correlation on kept columns. For `y = resample x w`,
  `corrS y j l` is a correlation of the weighted unit columns `w_i a_ij` (`a = colA x`), so it
  is within `4(h/2 + r²/n)` of `corrS x j l` on the weight event where the polarised quadratic
  forms `quadQ (a_j ± a_l)` are at most `h` and the linear forms `linW a_j` at most `r`.
  Tails: `quad_tail_gen`, `lin_tail_gen` (bounded weights only; no data moments).
-/
import SelfNormalized.Section814CorrData

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

/-- Quadratic tail for a general coefficient vector. -/
theorem quad_tail_gen (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    (b : Vec n) {Mb Sb h : ℝ} (hMb0 : 0 < Mb) (hSb0 : 0 < Sb) (hMb : ∀ i, b i ^ 2 ≤ Mb)
    (hSb : ∑ i, b i ^ 2 ≤ Sb) (hh : 0 ≤ h) (hle : h ≤ 2 * (B ^ 2 + 1) * Sb) :
    (sample ν n).real {w | h < |quadQ b w|} ≤
      2 * Real.exp (-(h ^ 2 / (4 * ((B ^ 2 + 1) ^ 2 * (Mb * Sb))))) := by
  set A₂ := (B ^ 2 + 1) ^ 2
  have hB1 : 1 ≤ B ^ 2 + 1 := by nlinarith [sq_nonneg B]
  have hA₂ : 0 < A₂ := by positivity
  set V := Mb * Sb
  have hV : 0 < V := by positivity
  have h4 : ∑ i, b i ^ 4 ≤ V := by
    calc ∑ i, b i ^ 4 = ∑ i, b i ^ 2 * b i ^ 2 := sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, Mb * b i ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hMb i) (sq_nonneg _)
      _ = Mb * ∑ i, b i ^ 2 := by rw [mul_sum]
      _ ≤ V := mul_le_mul_of_nonneg_left hSb hMb0.le
  set lam := h / (2 * (A₂ * V))
  have hlam : 0 ≤ lam := by positivity
  have hlB : ∀ i, |lam * b i ^ 2| * (B ^ 2 + 1) ≤ 1 := fun i => by
    rw [abs_of_nonneg (by positivity)]
    calc lam * b i ^ 2 * (B ^ 2 + 1) ≤ lam * Mb * (B ^ 2 + 1) := by gcongr; exact hMb i
      _ = h / (2 * (B ^ 2 + 1) * Sb) := by simp only [lam, A₂, V]; field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hle
  have q1 := quad_tail_h ν weights b (h := h) hlam
  have f1 := quad_mgf_le ν weights hB 0 lam b (fun i => by simp) hlB
  have f2 := quad_mgf_le ν weights hB 0 (-lam) b (fun i => by simp) (fun i => by
    rw [neg_mul, abs_neg]; exact hlB i)
  simp only [zero_mul, tiltNorm_zero, prod_const_one, one_mul, abs_zero, mul_zero, add_zero,
    neg_sq] at f1 f2
  simp only [zero_mul, zero_add] at q1 f1 f2
  have hexp : -(lam * h) + lam ^ 2 * A₂ * ∑ i, b i ^ 4 ≤ -(h ^ 2 / (4 * (A₂ * V))) := by
    have : lam ^ 2 * A₂ * ∑ i, b i ^ 4 ≤ lam ^ 2 * A₂ * V := by gcongr
    have e : lam ^ 2 * A₂ * V = h ^ 2 / (4 * (A₂ * V)) := by simp only [lam]; field_simp; ring
    have e' : lam * h = 2 * (h ^ 2 / (4 * (A₂ * V))) := by simp only [lam]; field_simp; ring
    linarith
  refine q1.trans ?_
  calc Real.exp (-(lam * h)) * ((∫ w, Real.exp (lam * quadQ b w) ∂sample ν n) +
        ∫ w, Real.exp (-lam * quadQ b w) ∂sample ν n) ≤
      Real.exp (-(lam * h)) * (2 * Real.exp (lam ^ 2 * A₂ * ∑ i, b i ^ 4)) := by
        gcongr
        simp only [A₂]; linarith [f1, f2]
    _ = 2 * Real.exp (-(lam * h) + lam ^ 2 * A₂ * ∑ i, b i ^ 4) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)

/-- Linear tail for a unit coefficient vector with small entries. -/
theorem lin_tail_gen (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    (a : Vec n) {M θ r : ℝ} (hM : 0 ≤ M) (hθ : 0 ≤ θ) (hS : ∑ i, a i ^ 2 = 1)
    (hMa : ∀ i, a i ^ 2 ≤ M) (hθB : θ * Real.sqrt M * B ≤ 1) :
    (sample ν n).real {w | r < |linW a w|} ≤
      2 * Real.exp (θ ^ 2 / 2 + θ ^ 3 * B ^ 3 * Real.sqrt M - θ * r) := by
  have hai : ∀ i, |a i| ≤ Real.sqrt M := fun i => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hMa i)
  have h3 : ∑ i, |a i| ^ 3 ≤ Real.sqrt M := by
    calc ∑ i, |a i| ^ 3 = ∑ i, |a i| * a i ^ 2 := sum_congr rfl fun i _ => by
          rw [← sq_abs (a i)]; ring
      _ ≤ ∑ i, Real.sqrt M * a i ^ 2 :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hai i) (sq_nonneg _)
      _ = Real.sqrt M := by rw [← mul_sum, hS, mul_one]
  have hτ : ∀ i, |θ * a i| * B ≤ 1 := fun i => by
    rw [abs_mul, abs_of_nonneg hθ]
    calc θ * |a i| * B ≤ θ * Real.sqrt M * B := by gcongr; exact hai i
      _ ≤ 1 := hθB
  have hτ' : ∀ i, |-θ * a i| * B ≤ 1 := fun i => by rw [neg_mul, abs_neg]; exact hτ i
  have l1 := lin_tail ν weights a (θ := θ) (r := r) hθ
  have z1 := tiltNorm_prod_le weights hB θ a hτ
  have z2 := tiltNorm_prod_le weights hB (-θ) a hτ'
  rw [hS] at z1 z2
  simp only [abs_neg, neg_sq, mul_one] at z1 z2
  rw [abs_of_nonneg hθ] at z1 z2
  have zb : Real.exp (θ ^ 2 / 2 + θ ^ 3 * B ^ 3 * ∑ i, |a i| ^ 3) ≤
      Real.exp (θ ^ 2 / 2 + θ ^ 3 * B ^ 3 * Real.sqrt M) := by
    gcongr
  refine l1.trans ?_
  calc Real.exp (-(θ * r)) * ((∏ i, tiltNorm ν (θ * a i)) + ∏ i, tiltNorm ν (-θ * a i)) ≤
      Real.exp (-(θ * r)) * (2 * Real.exp (θ ^ 2 / 2 + θ ^ 3 * B ^ 3 * Real.sqrt M)) := by
        gcongr; linarith [z1, z2, zb]
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-- Polarisation of the weighted cross term. -/
theorem cross_polar (a c w : Vec n) :
    ∑ i, a i * c i * (w i ^ 2 - 1) = (quadQ (a + c) w - quadQ (a - c) w) / 4 := by
  unfold quadQ
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]; ring

theorem cen_mul_sum (hn : 0 < n) (f g : Vec n) :
    ∑ i, (f i - (∑ k, f k) / n) * (g i - (∑ k, g k) / n) =
      ∑ i, f i * g i - (∑ k, f k) * (∑ k, g k) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Correlation of two columns that are affine images of centred vectors. -/
theorem corrS_of_affine {p : ℕ} (hn : 0 < n) (y : Rows n p) (j l : Fin p) {sj sl : ℝ}
    (hsj : 0 < sj) (hsl : 0 < sl) (f g : Vec n)
    (hj : ∀ i, dev y i j = sj * (f i - (∑ k, f k) / n))
    (hl : ∀ i, dev y i l = sl * (g i - (∑ k, g k) / n))
    (pj : 0 < ∑ i, f i ^ 2 - (∑ k, f k) ^ 2 / n) (pl : 0 < ∑ i, g i ^ 2 - (∑ k, g k) ^ 2 / n) :
    corrS y j l = (∑ i, f i * g i - (∑ k, f k) * (∑ k, g k) / n) /
      Real.sqrt ((∑ i, f i ^ 2 - (∑ k, f k) ^ 2 / n) * (∑ i, g i ^ 2 - (∑ k, g k) ^ 2 / n)) := by
  have Sj : ∑ i, dev y i j ^ 2 = sj ^ 2 * (∑ i, f i ^ 2 - (∑ k, f k) ^ 2 / n) := by
    simp only [hj, mul_pow, ← mul_sum]
    congr 1
    have := cen_mul_sum hn f f
    simp only [← sq] at this; rw [this]
  have Sl : ∑ i, dev y i l ^ 2 = sl ^ 2 * (∑ i, g i ^ 2 - (∑ k, g k) ^ 2 / n) := by
    simp only [hl, mul_pow, ← mul_sum]
    congr 1
    have := cen_mul_sum hn g g
    simp only [← sq] at this; rw [this]
  unfold corrS colA
  rw [Sj, Sl, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hsj.le,
    Real.sqrt_sq hsl.le, Real.sqrt_mul pj.le]
  have e : ∀ i, dev y i j / (sj * Real.sqrt (∑ i, f i ^ 2 - (∑ k, f k) ^ 2 / n)) *
      (dev y i l / (sl * Real.sqrt (∑ i, g i ^ 2 - (∑ k, g k) ^ 2 / n))) =
      (f i - (∑ k, f k) / n) * (g i - (∑ k, g k) / n) /
        (Real.sqrt (∑ i, f i ^ 2 - (∑ k, f k) ^ 2 / n) * Real.sqrt (∑ i, g i ^ 2 - (∑ k, g k) ^ 2 / n)) := by
    intro i
    have a1 := Real.sqrt_pos.mpr pj
    have a2 := Real.sqrt_pos.mpr pl
    rw [hj, hl, mul_div_mul_left _ _ hsj.ne', mul_div_mul_left _ _ hsl.ne', div_mul_div_comm]
  simp only [e, ← sum_div, cen_mul_sum hn]

/-- `corrS` of the resampled array via the weighted unit columns. -/
theorem corrS_resample {p : ℕ} (hn : 0 < n) (x : Rows n p) (w : Vec n) (j l : Fin p)
    (hDj : 0 < ∑ i, dev x i j ^ 2) (hDl : 0 < ∑ i, dev x i l ^ 2)
    (pj : 0 < ∑ i, (w i * colA x j i) ^ 2 - (∑ k, w k * colA x j k) ^ 2 / n)
    (pl : 0 < ∑ i, (w i * colA x l i) ^ 2 - (∑ k, w k * colA x l k) ^ 2 / n) :
    corrS (resample x w) j l =
      (∑ i, (w i * colA x j i) * (w i * colA x l i) -
          (∑ k, w k * colA x j k) * (∑ k, w k * colA x l k) / n) /
        Real.sqrt ((∑ i, (w i * colA x j i) ^ 2 - (∑ k, w k * colA x j k) ^ 2 / n) *
          (∑ i, (w i * colA x l i) ^ 2 - (∑ k, w k * colA x l k) ^ 2 / n)) := by
  have aff : ∀ m, 0 < ∑ i, dev x i m ^ 2 → ∀ i, dev (resample x w) i m =
      Real.sqrt (∑ i, dev x i m ^ 2) * (w i * colA x m i - (∑ k, w k * colA x m k) / n) := by
    intro m hD i
    have hs := Real.sqrt_pos.mpr hD
    rw [dev_resample]
    unfold wMean colA
    have : ∀ k, w k * (dev x k m / Real.sqrt (∑ i, dev x i m ^ 2)) =
        (w k * dev x k m) / Real.sqrt (∑ i, dev x i m ^ 2) := fun k => by ring
    simp only [this, ← sum_div]
    field_simp
    ring
  exact corrS_of_affine hn _ j l (Real.sqrt_pos.mpr hDj) (Real.sqrt_pos.mpr hDl) _ _
    (aff j hDj) (aff l hDl) pj pl

/-- Weight event for the bootstrap correlations on a column set `S`. -/
def wCorrEvent {p : ℕ} (x : Rows n p) (S : Finset (Fin p)) (h r : ℝ) : Set (Vec n) :=
  {w | ∀ j ∈ S, ∀ l ∈ S, |quadQ (colA x j + colA x l) w| ≤ h ∧
    |quadQ (colA x j - colA x l) w| ≤ h ∧ |linW (colA x j) w| ≤ r}

theorem corrS_self_le_one {p : ℕ} (x : Rows n p) (j l : Fin p) (hDj : 0 < ∑ i, dev x i j ^ 2)
    (hDl : 0 < ∑ i, dev x i l ^ 2) : |corrS x j l| ≤ 1 := by
  have sj := colA_sq_sum x j hDj
  have sl := colA_sq_sum x l hDl
  unfold corrS
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i, |colA x j i * colA x l i| ≤ (colA x j i ^ 2 + colA x l i ^ 2) / 2 := fun i => by
    rw [abs_mul]; nlinarith [sq_nonneg (|colA x j i| - |colA x l i|), sq_abs (colA x j i), sq_abs (colA x l i)]
  calc _ ≤ ∑ i, (colA x j i ^ 2 + colA x l i ^ 2) / 2 := sum_le_sum fun i _ => this i
    _ = 1 := by rw [← sum_div, sum_add_distrib, sj, sl]; norm_num

/-- **Bootstrap correlation on the weight event.** -/
theorem wcorr_on_event {p : ℕ} (hn : 0 < n) (x : Rows n p) (S : Finset (Fin p)) {h r : ℝ}
    (w : Vec n) (hw : w ∈ wCorrEvent x S h r) {j l : Fin p} (hj : j ∈ S) (hl : l ∈ S)
    (hDj : 0 < ∑ i, dev x i j ^ 2) (hDl : 0 < ∑ i, dev x i l ^ 2)
    (hη : h / 2 + (r / Real.sqrt n) ^ 2 ≤ 1 / 2) :
    |corrS (resample x w) j l - corrS x j l| ≤ 4 * (h / 2 + (r / Real.sqrt n) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn := Real.sqrt_pos.mpr hn'
  have hsn2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  -- generic pieces for a pair (a, b) of columns in S
  have cross : ∀ a ∈ S, ∀ b ∈ S, |∑ i, (w i * colA x a i) * (w i * colA x b i) - corrS x a b| ≤ h / 2 := by
    intro a ha b hb
    obtain ⟨q1, q2, -⟩ := hw a ha b hb
    have e : ∑ i, (w i * colA x a i) * (w i * colA x b i) - corrS x a b =
        ∑ i, colA x a i * colA x b i * (w i ^ 2 - 1) := by
      unfold corrS; rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_; ring
    rw [e, cross_polar]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := abs_sub (quadQ (colA x a + colA x b) w) (quadQ (colA x a - colA x b) w)
    rw [div_le_iff₀ (by norm_num)]; linarith
  have mean : ∀ a ∈ S, |(∑ k, w k * colA x a k) / Real.sqrt n| ≤ r / Real.sqrt n := by
    intro a ha
    obtain ⟨-, -, l1⟩ := hw a ha a ha
    rw [abs_div, abs_of_pos hsn]
    apply div_le_div_of_nonneg_right _ hsn.le
    unfold linW at l1
    have : ∑ k, w k * colA x a k = ∑ k, colA x a k * w k := sum_congr rfl fun k _ => mul_comm _ _
    rw [this]; exact l1
  have self1 : ∀ a ∈ S, 0 < ∑ i, dev x i a ^ 2 → |∑ i, (w i * colA x a i) ^ 2 - 1| ≤ h / 2 := by
    intro a ha hD
    have := cross a ha a ha
    have c1 : corrS x a a = 1 := by unfold corrS; simp only [← sq]; exact colA_sq_sum x a hD
    rw [c1] at this; simp only [← sq] at this; exact this
  have fm : ∀ a : Fin p, (∑ k, w k * colA x a k) ^ 2 / n = ((∑ k, w k * colA x a k) / Real.sqrt n) ^ 2 := by
    intro a; rw [div_pow, hsn2]
  have fm2 : (∑ k, w k * colA x j k) * (∑ k, w k * colA x l k) / n =
      (∑ k, w k * colA x j k) / Real.sqrt n * ((∑ k, w k * colA x l k) / Real.sqrt n) := by
    rw [div_mul_div_comm, ← sq, hsn2]
  have hμ0 : 0 ≤ r / Real.sqrt n := (abs_nonneg _).trans (mean j hj)
  have pos : ∀ a ∈ S, 0 < ∑ i, dev x i a ^ 2 →
      0 < ∑ i, (w i * colA x a i) ^ 2 - (∑ k, w k * colA x a k) ^ 2 / n := by
    intro a ha hD
    have h1 := (abs_le.mp (self1 a ha hD)).1
    have h2 : ((∑ k, w k * colA x a k) / Real.sqrt n) ^ 2 ≤ (r / Real.sqrt n) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mean a ha) 2
    rw [fm]; nlinarith
  rw [corrS_resample hn x w j l hDj hDl (pos j hj hDj) (pos l hl hDl), fm, fm, fm2]
  exact corr_close (corrS_self_le_one x j l hDj hDl) (cross j hj l hl) (self1 j hj hDj)
    (self1 l hl hDl) (mean j hj) (mean l hl) hη

/-- **Probability of the weight event.** -/
theorem wcorr_event_compl_le {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (x : Rows n p) (S : Finset (Fin p)) (hD : ∀ j ∈ S, 0 < ∑ i, dev x i j ^ 2)
    {M₁ h r θ : ℝ} (hM₁ : 0 < M₁) (hMa : ∀ j ∈ S, ∀ i, colA x j i ^ 2 ≤ M₁) (hh : 0 ≤ h)
    (hle : h ≤ 2 * (B ^ 2 + 1) * 4) (hθ : 0 ≤ θ) (hθB : θ * Real.sqrt M₁ * B ≤ 1) :
    (sample ν n).real (wCorrEvent x S h r)ᶜ ≤ (S.card : ℝ) ^ 2 *
      (4 * Real.exp (-(h ^ 2 / (4 * ((B ^ 2 + 1) ^ 2 * (4 * M₁ * 4))))) +
        2 * Real.exp (θ ^ 2 / 2 + θ ^ 3 * B ^ 3 * Real.sqrt M₁ - θ * r)) := by
  have hsub : (wCorrEvent x S h r)ᶜ ⊆ ⋃ jl ∈ S ×ˢ S,
      ({w | h < |quadQ (colA x jl.1 + colA x jl.2) w|} ∪ {w | h < |quadQ (colA x jl.1 - colA x jl.2) w|}
        ∪ {w | r < |linW (colA x jl.1) w|}) := by
    intro w hw
    simp only [wCorrEvent, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_and_or, not_le] at hw
    obtain ⟨j, hj, l, hl, hc⟩ := hw
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq]
    refine ⟨(j, l), Finset.mem_product.mpr ⟨hj, hl⟩, ?_⟩
    rcases hc with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1
  have term : ∀ jl ∈ S ×ˢ S, (sample ν n).real
      ({w | h < |quadQ (colA x jl.1 + colA x jl.2) w|} ∪ {w | h < |quadQ (colA x jl.1 - colA x jl.2) w|}
        ∪ {w | r < |linW (colA x jl.1) w|}) ≤
      4 * Real.exp (-(h ^ 2 / (4 * ((B ^ 2 + 1) ^ 2 * (4 * M₁ * 4))))) +
        2 * Real.exp (θ ^ 2 / 2 + θ ^ 3 * B ^ 3 * Real.sqrt M₁ - θ * r) := by
    intro jl hjl
    obtain ⟨hj, hl⟩ := Finset.mem_product.mp hjl
    set a := colA x jl.1
    set c := colA x jl.2
    have sa := colA_sq_sum x jl.1 (hD _ hj)
    have sc := colA_sq_sum x jl.2 (hD _ hl)
    have ma := hMa _ hj
    have mc := hMa _ hl
    have hM4 : ∀ (b : Vec n), (∀ i, b i ^ 2 ≤ 2 * a i ^ 2 + 2 * c i ^ 2) → ∀ i, b i ^ 2 ≤ 4 * M₁ :=
      fun b hb i => (hb i).trans (by linarith [ma i, mc i])
    have hS4 : ∀ (b : Vec n), (∀ i, b i ^ 2 ≤ 2 * a i ^ 2 + 2 * c i ^ 2) → ∑ i, b i ^ 2 ≤ 4 := by
      intro b hb
      calc ∑ i, b i ^ 2 ≤ ∑ i, (2 * a i ^ 2 + 2 * c i ^ 2) := sum_le_sum fun i _ => hb i
        _ = 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, sa, sc]; norm_num
    have bp : ∀ i, (a + c) i ^ 2 ≤ 2 * a i ^ 2 + 2 * c i ^ 2 := fun i => by
      simp only [Pi.add_apply]; nlinarith [sq_nonneg (a i - c i)]
    have bm : ∀ i, (a - c) i ^ 2 ≤ 2 * a i ^ 2 + 2 * c i ^ 2 := fun i => by
      simp only [Pi.sub_apply]; nlinarith [sq_nonneg (a i + c i)]
    have q1 := quad_tail_gen ν weights hB (a + c) (by positivity) (by norm_num) (hM4 _ bp) (hS4 _ bp) hh hle
    have q2 := quad_tail_gen ν weights hB (a - c) (by positivity) (by norm_num) (hM4 _ bm) (hS4 _ bm) hh hle
    have l1 := lin_tail_gen ν weights hB a (r := r) hM₁.le hθ sa ma hθB
    calc _ ≤ _ := measureReal_union_le _ _
      _ ≤ (sample ν n).real {w | h < |quadQ (a + c) w|} + (sample ν n).real {w | h < |quadQ (a - c) w|} +
          (sample ν n).real {w | r < |linW a w|} := by
            gcongr; exact measureReal_union_le _ _
      _ ≤ _ := by linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ ∑ jl ∈ S ×ˢ S, (sample ν n).real
      ({w | h < |quadQ (colA x jl.1 + colA x jl.2) w|} ∪ {w | h < |quadQ (colA x jl.1 - colA x jl.2) w|}
        ∪ {w | r < |linW (colA x jl.1) w|}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _jl ∈ S ×ˢ S, (4 * Real.exp (-(h ^ 2 / (4 * ((B ^ 2 + 1) ^ 2 * (4 * M₁ * 4))))) +
        2 * Real.exp (θ ^ 2 / 2 + θ ^ 3 * B ^ 3 * Real.sqrt M₁ - θ * r)) := sum_le_sum term
    _ = _ := by rw [sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring

/-- Kept columns have small unit coefficients on the correlation event. -/
theorem kept_colA_le {p : ℕ} (hn : 0 < n) (x : Rows n p) (j : Fin p) {τ : ℝ} (hτ : 0 < τ)
    (kj : ∀ i, |x i j| ≤ τ) (hD : (n : ℝ) / 2 ≤ ∑ i, dev x i j ^ 2) (i : Fin n) :
    colA x j i ^ 2 ≤ 8 * τ ^ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hDp : 0 < ∑ i, dev x i j ^ 2 := lt_of_lt_of_le (by positivity) hD
  have hm : |(∑ k, x k j) / n| ≤ τ := by
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ k, x k j| ≤ ∑ k, |x k j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, τ := sum_le_sum fun k _ => kj k
      _ = τ * n := by simp [mul_comm]
  have hd : |dev x i j| ≤ 2 * τ := by
    unfold dev
    have := abs_sub (x i j) ((∑ k, x k j) / n)
    linarith [kj i]
  unfold colA
  rw [div_pow, Real.sq_sqrt hDp.le, div_le_div_iff₀ hDp hn']
  have h4 : dev x i j ^ 2 ≤ 4 * τ ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (dev x i j)]
  nlinarith [sq_nonneg τ]

/-- **Correlation condition of the population sieve** on the two events. -/
theorem hcorr_of_events {p : ℕ} (P : ProbabilityMeasure (Vec p)) {M κ K M₆ : ℝ}
    (data : dataClass6 P M κ K M₆) (hn : 0 < n) {τ δ h r : ℝ} (hτ : 0 < τ)
    (x : Rows n p) (hx : x ∈ corrEvent P τ δ) (S : Finset (Fin p))
    (hkeep : ∀ j ∈ S, ∀ i, |x i j| ≤ τ)
    (hη₁ : (δ + 4 * M₆ / τ ^ 4) + (δ + M₆ / τ ^ 5) ^ 2 ≤ 1 / 2)
    (w : Vec n) (hw : w ∈ wCorrEvent x S h r) (hη₂ : h / 2 + (r / Real.sqrt n) ^ 2 ≤ 1 / 2)
    (A'' : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j l, ∑ m, A'' j m * A'' l m = ∫ y, y j * y l ∂(P : Measure (Vec p))) :
    ∀ j ∈ S, ∀ l ∈ S, |corrS (resample x w) j l - ∑ m, A'' j m * A'' l m| ≤
      4 * ((δ + 4 * M₆ / τ ^ 4) + (δ + M₆ / τ ^ 5) ^ 2) + 4 * (h / 2 + (r / Real.sqrt n) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro j hj l hl
  obtain ⟨Dj, c1⟩ := corr_on_event P data hn hτ x hx (hkeep j hj) (hkeep l hl) hη₁
  obtain ⟨Dl, -⟩ := corr_on_event P data hn hτ x hx (hkeep l hl) (hkeep j hj) hη₁
  have Dj' : 0 < ∑ i, dev x i j ^ 2 := lt_of_lt_of_le (by positivity) Dj
  have Dl' : 0 < ∑ i, dev x i l ^ 2 := lt_of_lt_of_le (by positivity) Dl
  have c2 := wcorr_on_event hn x S w hw hj hl Dj' Dl' hη₂
  rw [hA]
  have := abs_sub_le (corrS (resample x w) j l) (corrS x j l) (∫ y, y j * y l ∂(P : Measure (Vec p)))
  linarith

end Section811
end OrdinaryWildThreeHalves
