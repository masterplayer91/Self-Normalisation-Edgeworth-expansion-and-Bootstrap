/-
  Scalar concentration for tilted, truncated coordinates.
  * `tilted_var_lower`: a tilt with `|g| ≤ L` keeps at least `e^{-2L}` of the variance.
  * `chf_tilt_cut_large`: the tilted truncated coordinate inherits the data Cramér bound up to
    `2 P(|x_j| > H) + 2e^{2L} E|g|`.
  * `cramer_coord`: the projected Cramér condition (C) with `J = {j}`, `t = 0` is scalar Cramér.
-/
import SelfNormalized.Section813ChfBounds
import SelfNormalized.DoubleWild

noncomputable section

open MeasureTheory Real

namespace OrdinaryWildThreeHalves
namespace Section813

/-- **Variance under a bounded tilt.** -/
theorem tilted_var_lower {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ} (gm : Measurable g) {L : ℝ} (hg : ∀ x, |g x| ≤ L) {Z : α → ℝ} (Zm : Measurable Z)
    {B : ℝ} (hZ : ∀ x, |Z x| ≤ B) :
    exp (-(2 * L)) * ∫ x, (Z x - ∫ y, Z y ∂μ) ^ 2 ∂μ ≤
      ∫ x, (Z x - ∫ y, Z y ∂μ.tilted g) ^ 2 ∂μ.tilted g := by
  have hei : Integrable (fun x => exp (g x)) μ :=
    Integrable.mono' (integrable_const (exp L)) gm.exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr ((le_abs_self _).trans (hg x)))
  set Zn := ∫ x, exp (g x) ∂μ
  have hZn : Zn ≤ exp L := by
    have : Zn ≤ ∫ _x, exp L ∂μ := integral_mono hei (integrable_const _)
      fun x => exp_le_exp.mpr ((le_abs_self _).trans (hg x))
    simpa using this
  have hZn0 : 0 < Zn := integral_exp_pos hei
  have hZi : Integrable Z μ := Integrable.mono' (integrable_const B) Zm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hZ x)
  set c := ∫ y, Z y ∂μ.tilted g
  have hsq : Integrable (fun x => (Z x - c) ^ 2) μ :=
    Integrable.mono' (integrable_const ((B + |c|) ^ 2)) ((Zm.sub_const c).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hZ x])) 2)
  -- the untilted second moment about `c` dominates the variance
  have hvar : ∫ x, (Z x - ∫ y, Z y ∂μ) ^ 2 ∂μ ≤ ∫ x, (Z x - c) ^ 2 ∂μ := by
    set m := ∫ y, Z y ∂μ
    have hsq' : Integrable (fun x => (Z x - m) ^ 2) μ :=
      Integrable.mono' (integrable_const ((B + |m|) ^ 2)) ((Zm.sub_const m).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hZ x])) 2)
    have e : (fun x => (Z x - c) ^ 2) =
        fun x => (Z x - m) ^ 2 + (2 * (m - c) * (Z x - m) + (m - c) ^ 2) := by
      funext x; ring
    have hl : Integrable (fun x => 2 * (m - c) * (Z x - m)) μ :=
      (hZi.sub (integrable_const m)).const_mul _
    rw [e, integral_add (f := fun x => (Z x - m) ^ 2)
        (g := fun x => 2 * (m - c) * (Z x - m) + (m - c) ^ 2) hsq' (hl.add (integrable_const _)),
      integral_add (f := fun x => 2 * (m - c) * (Z x - m)) (g := fun _ => (m - c) ^ 2) hl
        (integrable_const _),
      MeasureTheory.integral_const_mul, integral_sub hZi (integrable_const m)]
    simp only [MeasureTheory.integral_const, measureReal_univ_eq_one, one_smul, sub_self, mul_zero,
      zero_add]
    linarith [sq_nonneg (m - c)]
  rw [integral_tilted]
  simp only [smul_eq_mul]
  calc exp (-(2 * L)) * ∫ x, (Z x - ∫ y, Z y ∂μ) ^ 2 ∂μ
      ≤ exp (-(2 * L)) * ∫ x, (Z x - c) ^ 2 ∂μ := mul_le_mul_of_nonneg_left hvar (exp_pos _).le
    _ = ∫ x, exp (-(2 * L)) * (Z x - c) ^ 2 ∂μ := (MeasureTheory.integral_const_mul _ _).symm
    _ ≤ ∫ x, exp (g x) / Zn * (Z x - c) ^ 2 ∂μ := by
        refine integral_mono (hsq.const_mul _) ?_ fun x => ?_
        · refine Integrable.mono' (hsq.const_mul (exp L / Zn)) ?_ (Filter.Eventually.of_forall
            fun x => ?_)
          · exact ((gm.exp.div_const Zn).mul ((Zm.sub_const c).pow_const 2)).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (exp_le_exp.mpr ((le_abs_self _).trans (hg x))) hZn0.le) (sq_nonneg _)
        · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rw [le_div_iff₀ hZn0]
          calc exp (-(2 * L)) * Zn ≤ exp (-(2 * L)) * exp L :=
                mul_le_mul_of_nonneg_left hZn (exp_pos _).le
            _ = exp (-L) := by rw [← exp_add]; ring_nf
            _ ≤ exp (g x) := exp_le_exp.mpr (by linarith [(abs_le.mp (hg x)).1])

/-- **Scalar Cramér from (C).** -/
theorem cramer_coord {p : ℕ} (P : ProbabilityMeasure (Vec p)) {Cstar bC ρ : ℝ} {n : ℕ}
    (hC : DoubleWild.ProjCramer P Cstar bC ρ n) (hJ : 1 ≤ ⌈Cstar * log (exp 1 * n)⌉₊) (j : Fin p)
    {s : ℝ} (hs : bC ≤ |s|) :
    ‖∫ y, Complex.exp (↑(s * y j) * Complex.I) ∂(P : Measure (Vec p))‖ ≤ ρ := by
  have h := hC {j} (Finset.singleton_nonempty j) (by simpa using hJ) (Pi.single j s) 0
    (by simp [Real.sqrt_sq_eq_abs, hs])
  simp only [Finset.sum_singleton, Pi.single_eq_same, Pi.zero_apply, zero_mul, add_zero] at h
  convert h using 3; funext y; rw [mul_comm]

/-- **Large-frequency bound for the tilted truncated coordinate.** -/
theorem chf_tilt_cut_large {p : ℕ} (P : ProbabilityMeasure (Vec p)) (j : Fin p) (H : ℝ)
    {g : Vec p → ℝ} (gm : Measurable g) {L : ℝ} (hg : ∀ x, |g x| ≤ L) {ρ s : ℝ}
    (hcr : ‖∫ y, Complex.exp (↑(s * y j) * Complex.I) ∂(P : Measure (Vec p))‖ ≤ ρ) :
    ‖∫ x, Complex.exp (↑(s * cut H (x j)) * Complex.I) ∂(P : Measure (Vec p)).tilted g‖ ≤
      ρ + 2 * (P : Measure (Vec p)).real {x | H < |x j|} +
        2 * exp (2 * L) * ∫ x, |g x| ∂(P : Measure (Vec p)) := by
  have Ym : Measurable fun x : Vec p => cut H (x j) := (cut_measurable H).comp (measurable_pi_apply j)
  have h1 := chf_tilted_close (P : Measure (Vec p)) gm hg Ym s
  have h2 := chf_map_close (P : Measure (Vec p)) Ym (measurable_pi_apply j) s
  have hsub : (P : Measure (Vec p)).real {x | cut H (x j) ≠ x j} ≤
      (P : Measure (Vec p)).real {x | H < |x j|} := by
    refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
    simp only [Set.mem_setOf_eq, cut] at hx ⊢
    by_contra hc; push_neg at hc; simp [hc] at hx
  have h3 := norm_le_norm_add_norm_sub' (∫ x, Complex.exp (↑(s * cut H (x j)) * Complex.I)
      ∂(P : Measure (Vec p)).tilted g)
    (∫ x, Complex.exp (↑(s * cut H (x j)) * Complex.I) ∂(P : Measure (Vec p)))
  have h4 := norm_le_norm_add_norm_sub' (∫ x, Complex.exp (↑(s * cut H (x j)) * Complex.I)
      ∂(P : Measure (Vec p))) (∫ y, Complex.exp (↑(s * y j) * Complex.I) ∂(P : Measure (Vec p)))

  linarith

end Section813
end OrdinaryWildThreeHalves

namespace OrdinaryWildThreeHalves
namespace Section813

theorem chf_normsq (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ‖chf μ t‖ ^ 2 = ∫ z, cos (t * (z.1 - z.2)) ∂μ.prod μ := by
  have hc : ∀ u : ℝ, (starRingEnd ℂ) (Complex.exp (↑u * Complex.I)) =
      Complex.exp (↑(-u) * Complex.I) := by
    intro u; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  have hconj : (starRingEnd ℂ) (chf μ t) = ∫ y, Complex.exp (↑(-(t * y)) * Complex.I) ∂μ := by
    unfold chf; rw [← integral_conj]; simp_rw [hc]
  have hprod : chf μ t * (starRingEnd ℂ) (chf μ t) =
      ∫ z, Complex.exp (↑(t * (z.1 - z.2)) * Complex.I) ∂μ.prod μ := by
    rw [hconj]; unfold chf
    rw [← integral_prod_mul (μ := μ) (ν := μ) (fun x => Complex.exp (↑(t * x) * Complex.I))
      (fun y => Complex.exp (↑(-(t * y)) * Complex.I))]
    congr 1; funext z; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hn : ‖chf μ t‖ ^ 2 = (chf μ t * (starRingEnd ℂ) (chf μ t)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hn, hprod]
  have hint : Integrable (fun z : ℝ × ℝ => Complex.exp (↑(t * (z.1 - z.2)) * Complex.I)) (μ.prod μ) :=
    Integrable.mono' (integrable_const 1) (by fun_prop : Continuous fun z : ℝ × ℝ =>
      Complex.exp (↑(t * (z.1 - z.2)) * Complex.I)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have h := integral_re hint
  simp only [RCLike.re_to_complex] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    simp only; rw [Complex.exp_ofReal_mul_I_re])

theorem one_sub_cos_two_mul_le (x : ℝ) : 1 - cos (2 * x) ≤ 4 * (1 - cos x) := by
  rw [cos_two_mul]; nlinarith [cos_le_one x, neg_one_le_cos x]

theorem chf_doubling (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    1 - ‖chf μ (2 * t)‖ ^ 2 ≤ 4 * (1 - ‖chf μ t‖ ^ 2) := by
  rw [chf_normsq, chf_normsq]
  have hi : ∀ r : ℝ, Integrable (fun z : ℝ × ℝ => cos (r * (z.1 - z.2))) (μ.prod μ) := fun r =>
    Integrable.mono' (integrable_const 1) (by fun_prop : Continuous fun z : ℝ × ℝ =>
      cos (r * (z.1 - z.2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have e1 : 1 - ∫ z, cos (2 * t * (z.1 - z.2)) ∂μ.prod μ =
      ∫ z, (1 - cos (2 * t * (z.1 - z.2))) ∂μ.prod μ := by
    rw [integral_sub (integrable_const 1) (hi _)]; simp
  have e2 : 4 * (1 - ∫ z, cos (t * (z.1 - z.2)) ∂μ.prod μ) =
      ∫ z, 4 * (1 - cos (t * (z.1 - z.2))) ∂μ.prod μ := by
    rw [MeasureTheory.integral_const_mul, integral_sub (integrable_const 1) (hi _)]; simp
  rw [e1, e2]
  refine integral_mono ((integrable_const 1).sub (hi _)) (((integrable_const 1).sub (hi _)).const_mul 4)
    fun z => ?_
  have := one_sub_cos_two_mul_le (t * (z.1 - z.2))
  simp only
  rwa [show 2 * (t * (z.1 - z.2)) = 2 * t * (z.1 - z.2) by ring] at this

theorem chf_doubling_iter (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) (k : ℕ) :
    1 - ‖chf μ (2 ^ k * t)‖ ^ 2 ≤ 4 ^ k * (1 - ‖chf μ t‖ ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := chf_doubling μ (2 ^ k * t)
    rw [show 2 * (2 ^ k * t) = 2 ^ (k + 1) * t by ring] at h
    calc 1 - ‖chf μ (2 ^ (k + 1) * t)‖ ^ 2 ≤ 4 * (1 - ‖chf μ (2 ^ k * t)‖ ^ 2) := h
      _ ≤ 4 * (4 ^ k * (1 - ‖chf μ t‖ ^ 2)) := by linarith
      _ = _ := by ring

theorem chf_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] : chf μ 0 = 1 := by
  simp [chf]

/-- **Small frequencies from Cramér alone.** If `‖φ(s)‖ ≤ ρ < 1` for `|s| ≥ b`, then
`‖φ(s)‖ ≤ 1 - (1-ρ²)/(8b²) s²` for `|s| ≤ b`. -/
theorem small_from_cramer (μ : Measure ℝ) [IsProbabilityMeasure μ] {b ρ : ℝ} (hb : 0 < b)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hcr : ∀ s, b ≤ |s| → ‖chf μ s‖ ≤ ρ) {s : ℝ} (hs : |s| ≤ b) :
    ‖chf μ s‖ ≤ 1 - (1 - ρ ^ 2) / (8 * b ^ 2) * s ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [chf_zero]
  have hsp : 0 < |s| := abs_pos.mpr hs0
  -- the least doubling reaching `b`
  have hex : ∃ k : ℕ, b ≤ 2 ^ k * |s| := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b / |s|) (by norm_num : (1:ℝ) < 2)
    exact ⟨k, by rw [div_lt_iff₀ hsp] at hk; linarith⟩
  classical
  set k := Nat.find hex
  have hk : b ≤ 2 ^ k * |s| := Nat.find_spec hex
  have hk2 : 2 ^ k * |s| ≤ 2 * b := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero, one_mul]; linarith
    · have hlt := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push_neg at hlt
      have : (2:ℝ) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; nlinarith
  have hc := hcr (2 ^ k * s) (by rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k)]; exact hk)
  have hit := chf_doubling_iter μ s k
  have hρ2 : ‖chf μ (2 ^ k * s)‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  have h4 : (4:ℝ) ^ k * s ^ 2 ≤ 4 * b ^ 2 := by
    have : (4:ℝ) ^ k * s ^ 2 = (2 ^ k * |s|) ^ 2 := by
      rw [mul_pow, sq_abs, ← pow_mul, show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k]
    rw [this]
    have h0 : 0 ≤ 2 ^ k * |s| := by positivity
    nlinarith
  have h4p : (0:ℝ) < 4 ^ k := by positivity
  -- 1 - ‖φ(s)‖² ≥ (1-ρ²)/4^k ≥ (1-ρ²) s² / (4b²)
  have hgap : (1 - ρ ^ 2) * s ^ 2 / (4 * b ^ 2) ≤ 1 - ‖chf μ s‖ ^ 2 := by
    have h1 : 1 - ρ ^ 2 ≤ 4 ^ k * (1 - ‖chf μ s‖ ^ 2) := by linarith
    have hn1 : ‖chf μ s‖ ≤ 1 := chf_norm_le_one μ s
    have hq : 0 ≤ 1 - ‖chf μ s‖ ^ 2 := by nlinarith [norm_nonneg (chf μ s)]
    have h3 : (1 - ρ ^ 2) * s ^ 2 ≤ (4 ^ k * s ^ 2) * (1 - ‖chf μ s‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg s); linarith
    have h6 := mul_le_mul_of_nonneg_right h4 hq
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- ‖φ‖ ≤ 1 - x/2 when ‖φ‖² ≤ 1 - x
  have hn0 := norm_nonneg (chf μ s)
  have hn1 : ‖chf μ s‖ ≤ 1 := chf_norm_le_one μ s
  have : (1 - ρ ^ 2) / (8 * b ^ 2) * s ^ 2 = ((1 - ρ ^ 2) * s ^ 2 / (4 * b ^ 2)) / 2 := by
    ring
  rw [this]
  nlinarith

end Section813
end OrdinaryWildThreeHalves

namespace OrdinaryWildThreeHalves
namespace Section813

theorem pi_map_coord {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (fm : Measurable f) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => μ)).map (fun x i => f (x i)) =
      Measure.pi (fun _ : Fin m => μ.map f) := by
  have hF : Measurable (fun x : Fin m → α => fun i => f (x i)) :=
    measurable_pi_lambda _ fun i => fm.comp (measurable_pi_apply i)
  haveI : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map fm.aemeasurable
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hs)]
  have : (fun x : Fin m → α => fun i => f (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => f ⁻¹' s i := by
    ext x; simp
  rw [this, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (Measure.map_apply fm (hs i)).symm

/-- **Concentration of a tilted truncated column half-sum.** Under the data Cramér bound for
coordinate `j` at frequencies `|s| ≥ b`, with `ρ' = ρ + 2P(|x_j| > H) + 2e^{2L}E|g| < 1`, the
normalized sum of `m` rows drawn from the tilted law satisfies
`P(|Σ cut_H(x_ij)/√m − β| ≤ u) ≤ (48/43)(u √(π/c) + 2ρ'^m)`, `c = (1-ρ'²)/(8b²)`. -/
theorem tilted_cut_concentration {p : ℕ} (P : ProbabilityMeasure (Vec p)) (j : Fin p) (H : ℝ)
    {g : Vec p → ℝ} (gm : Measurable g) {L : ℝ} (hg : ∀ x, |g x| ≤ L) {b ρ : ℝ} (hb : 0 < b)
    (hcr : ∀ s, b ≤ |s| → ‖∫ y, Complex.exp (↑(s * y j) * Complex.I) ∂(P : Measure (Vec p))‖ ≤ ρ)
    (hρ0 : 0 ≤ ρ)
    (hρ' : ρ + 2 * (P : Measure (Vec p)).real {x | H < |x j|} +
        2 * exp (2 * L) * ∫ x, |g x| ∂(P : Measure (Vec p)) < 1)
    {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) (β : ℝ) :
    haveI : IsProbabilityMeasure ((P : Measure (Vec p)).tilted g) :=
      isProbabilityMeasure_tilted (Integrable.mono' (integrable_const (exp L))
        gm.exp.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_exp.mpr ((le_abs_self _).trans (hg x))))
    (Measure.pi (fun _ : Fin m => (P : Measure (Vec p)).tilted g)).real
        {x | |(∑ i, cut H (x i j)) / √(m : ℝ) - β| ≤ u} ≤
      48 / 43 * (u * √(π / ((1 - (ρ + 2 * (P : Measure (Vec p)).real {x | H < |x j|} +
          2 * exp (2 * L) * ∫ x, |g x| ∂(P : Measure (Vec p))) ^ 2) / (8 * b ^ 2))) +
        2 * (ρ + 2 * (P : Measure (Vec p)).real {x | H < |x j|} +
          2 * exp (2 * L) * ∫ x, |g x| ∂(P : Measure (Vec p))) ^ m) := by
  haveI : IsProbabilityMeasure ((P : Measure (Vec p)).tilted g) :=
    isProbabilityMeasure_tilted (Integrable.mono' (integrable_const (exp L))
      gm.exp.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr ((le_abs_self _).trans (hg x))))
  set ρ' := ρ + 2 * (P : Measure (Vec p)).real {x | H < |x j|} +
    2 * exp (2 * L) * ∫ x, |g x| ∂(P : Measure (Vec p)) with hρ'def
  set Q := (P : Measure (Vec p)).tilted g
  have fm : Measurable fun x : Vec p => cut H (x j) := (cut_measurable H).comp (measurable_pi_apply j)
  set lawj := Q.map fun x : Vec p => cut H (x j)
  haveI : IsProbabilityMeasure lawj := isProbabilityMeasure_map fm.aemeasurable
  have hρ'0 : 0 ≤ ρ' := by
    have : 0 ≤ ∫ x, |g x| ∂(P : Measure (Vec p)) := integral_nonneg fun _ => abs_nonneg _
    have : 0 ≤ (P : Measure (Vec p)).real {x | H < |x j|} := measureReal_nonneg
    positivity
  have hchf : ∀ s, chf lawj s = ∫ x, Complex.exp (↑(s * cut H (x j)) * Complex.I) ∂Q := by
    intro s
    have hc : Continuous fun y : ℝ => Complex.exp (↑(s * y) * Complex.I) := by fun_prop
    unfold chf
    rw [integral_map fm.aemeasurable hc.aestronglyMeasurable]
  have hlarge : ∀ s, b ≤ |s| → ‖chf lawj s‖ ≤ ρ' := by
    intro s hs; rw [hchf]; exact chf_tilt_cut_large P j H gm hg (hcr s hs)
  have hsmall : ∀ s, |s| ≤ b → ‖chf lawj s‖ ≤ 1 - (1 - ρ' ^ 2) / (8 * b ^ 2) * s ^ 2 :=
    fun s hs => small_from_cramer lawj hb hρ'0 hρ' hlarge hs
  have hc : 0 < (1 - ρ' ^ 2) / (8 * b ^ 2) := by
    have : ρ' ^ 2 < 1 := by nlinarith
    have : 0 < 1 - ρ' ^ 2 := by linarith
    positivity
  have key := sum_concentration lawj hm hc hρ'0 hsmall hlarge hu β
  have hmap := pi_map_coord Q fm m
  have hS : Measurable fun y : Fin m → ℝ => (∑ i, y i) / √(m : ℝ) :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _
  have hset : MeasurableSet {y : Fin m → ℝ | |(∑ i, y i) / √(m : ℝ) - β| ≤ u} :=
    measurableSet_le ((hS.sub_const β).abs) measurable_const
  have hF : Measurable (fun x : Fin m → Vec p => fun i => cut H (x i j)) :=
    measurable_pi_lambda _ fun i => fm.comp (measurable_pi_apply i)
  rw [← hmap, map_measureReal_apply hF hset] at key
  exact key

end Section813
end OrdinaryWildThreeHalves
