/-
  §8.13.1 crossing at rate D²/n: concentration of the quadratic tangent half-sum under a bounded
  row tilt, with an exponentially small floor from the data Cramér condition (C).
  * `tilted_stat_concentration`: any statistic `Y` with Cramér beyond `b` keeps it under a tilt
    `|g| ≤ L` up to `2e^{2L}E|g|`; its normalized `m`-row sum has floor `2ρ'^m`.
  * `tangent_cramer`: condition (C) with `J = {j}` gives Cramér for `y_j − b(y_j² − 1)`.
  * `generic_tangent_cramer`: the 4.1 half-sum `genericHalf n b` with `n ≤ 3m`.
-/
import SelfNormalized.Section813StripTilt

noncomputable section

open MeasureTheory Real

namespace OrdinaryWildThreeHalves
namespace Section813

/-- **Tilted concentration for a general row statistic.** -/
theorem tilted_stat_concentration {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {Y : α → ℝ} (Ym : Measurable Y)
    {g : α → ℝ} (gm : Measurable g) {L : ℝ} (hg : ∀ x, |g x| ≤ L) {b ρ : ℝ} (hb : 0 < b)
    (hcr : ∀ s, b ≤ |s| → ‖∫ y, Complex.exp (↑(s * Y y) * Complex.I) ∂μ‖ ≤ ρ)
    (hρ0 : 0 ≤ ρ) (hρ' : ρ + 2 * exp (2 * L) * ∫ x, |g x| ∂μ < 1)
    {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) (β : ℝ) :
    haveI : IsProbabilityMeasure (μ.tilted g) :=
      isProbabilityMeasure_tilted (Integrable.mono' (integrable_const (exp L))
        gm.exp.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_exp.mpr ((le_abs_self _).trans (hg x))))
    (Measure.pi (fun _ : Fin m => μ.tilted g)).real
        {x | |(∑ i, Y (x i)) / √(m : ℝ) - β| ≤ u} ≤
      48 / 43 * (u * √(π / ((1 - (ρ + 2 * exp (2 * L) * ∫ x, |g x| ∂μ) ^ 2) / (8 * b ^ 2))) +
        2 * (ρ + 2 * exp (2 * L) * ∫ x, |g x| ∂μ) ^ m) := by
  haveI : IsProbabilityMeasure (μ.tilted g) :=
    isProbabilityMeasure_tilted (Integrable.mono' (integrable_const (exp L))
      gm.exp.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr ((le_abs_self _).trans (hg x))))
  set ρ' := ρ + 2 * exp (2 * L) * ∫ x, |g x| ∂μ with hρ'def
  set Q := μ.tilted g
  set lawj := Q.map Y
  haveI : IsProbabilityMeasure lawj := isProbabilityMeasure_map Ym.aemeasurable
  have hρ'0 : 0 ≤ ρ' := by
    have : 0 ≤ ∫ x, |g x| ∂μ := integral_nonneg fun _ => abs_nonneg _
    positivity
  have hchf : ∀ s, chf lawj s = ∫ x, Complex.exp (↑(s * Y x) * Complex.I) ∂Q := by
    intro s
    have hc : Continuous fun y : ℝ => Complex.exp (↑(s * y) * Complex.I) := by fun_prop
    unfold chf
    rw [integral_map Ym.aemeasurable hc.aestronglyMeasurable]
  have hlarge : ∀ s, b ≤ |s| → ‖chf lawj s‖ ≤ ρ' := by
    intro s hs; rw [hchf]
    have h1 := chf_tilted_close μ gm hg Ym s
    have h3 := norm_le_norm_add_norm_sub' (∫ x, Complex.exp (↑(s * Y x) * Complex.I) ∂Q)
      (∫ x, Complex.exp (↑(s * Y x) * Complex.I) ∂μ)
    have := hcr s hs
    linarith
  have hsmall : ∀ s, |s| ≤ b → ‖chf lawj s‖ ≤ 1 - (1 - ρ' ^ 2) / (8 * b ^ 2) * s ^ 2 :=
    fun s hs => small_from_cramer lawj hb hρ'0 hρ' hlarge hs
  have hc : 0 < (1 - ρ' ^ 2) / (8 * b ^ 2) := by
    have : ρ' ^ 2 < 1 := by nlinarith
    have : 0 < 1 - ρ' ^ 2 := by linarith
    positivity
  have key := sum_concentration lawj hm hc hρ'0 hsmall hlarge hu β
  have hmap := pi_map_coord Q Ym m
  have hS : Measurable fun y : Fin m → ℝ => (∑ i, y i) / √(m : ℝ) :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _
  have hset : MeasurableSet {y : Fin m → ℝ | |(∑ i, y i) / √(m : ℝ) - β| ≤ u} :=
    measurableSet_le ((hS.sub_const β).abs) measurable_const
  have hF : Measurable (fun x : Fin m → α => fun i => Y (x i)) :=
    measurable_pi_lambda _ fun i => Ym.comp (measurable_pi_apply i)
  rw [← hmap, map_measureReal_apply hF hset] at key
  exact key

/-- **Cramér for the quadratic tangent** from (C) with `J = {j}`. -/
theorem tangent_cramer {p : ℕ} (P : ProbabilityMeasure (Vec p)) {Cstar bC ρ : ℝ} {n : ℕ}
    (hC : DoubleWild.ProjCramer P Cstar bC ρ n) (hJ : 1 ≤ ⌈Cstar * log (exp 1 * n)⌉₊)
    (j : Fin p) (b : ℝ) {s : ℝ} (hs : bC ≤ |s|) :
    ‖∫ y, Complex.exp (↑(s * WildTangentStrip.tangentValue b (y j)) * Complex.I)
        ∂(P : Measure (Vec p))‖ ≤ ρ := by
  have hroot : bC ≤ √(s ^ 2 + (-(s * b)) ^ 2) := by
    refine hs.trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s * b)])
  have h := hC {j} (Finset.singleton_nonempty j) (by simpa using hJ) (Pi.single j s)
    (Pi.single j (-(s * b))) (by simpa using hroot)
  simp only [Finset.sum_singleton, Pi.single_eq_same] at h
  convert h using 3; funext y
  rw [mul_comm Complex.I]; congr 2
  unfold WildTangentStrip.tangentValue; ring

/-- **The 4.1 tangent half-sum at an exponentially small floor.** For `n ≤ 3m`,
`P(|genericHalf n b Z − z| ≤ h) ≤ (48/43)(√3 h √(π/c) + 2ρ'^m)` under the tilted row law. -/
theorem generic_tangent_cramer {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {Z : α → ℝ} (Zm : Measurable Z) (bt : ℝ)
    {g : α → ℝ} (gm : Measurable g) {L : ℝ} (hg : ∀ x, |g x| ≤ L) {b ρ : ℝ} (hb : 0 < b)
    (hcr : ∀ s, b ≤ |s| →
      ‖∫ y, Complex.exp (↑(s * WildTangentStrip.tangentValue bt (Z y)) * Complex.I) ∂μ‖ ≤ ρ)
    (hρ0 : 0 ≤ ρ) (hρ' : ρ + 2 * exp (2 * L) * ∫ x, |g x| ∂μ < 1)
    {m n : ℕ} [NeZero n] (hm : 0 < m) (card : n ≤ 3 * m) (z : ℝ) {h : ℝ} (hh : 0 < h) :
    haveI : IsProbabilityMeasure (μ.tilted g) :=
      isProbabilityMeasure_tilted (Integrable.mono' (integrable_const (exp L))
        gm.exp.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_exp.mpr ((le_abs_self _).trans (hg x))))
    (Measure.pi (fun _ : Fin m => μ.tilted g)).real
        {x | |WildTangentStrip.genericHalf n bt Z x - z| ≤ h} ≤
      48 / 43 * (√3 * h * √(π / ((1 - (ρ + 2 * exp (2 * L) * ∫ x, |g x| ∂μ) ^ 2) /
          (8 * b ^ 2))) + 2 * (ρ + 2 * exp (2 * L) * ∫ x, |g x| ∂μ) ^ m) := by
  haveI : IsProbabilityMeasure (μ.tilted g) :=
    isProbabilityMeasure_tilted (Integrable.mono' (integrable_const (exp L))
      gm.exp.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr ((le_abs_self _).trans (hg x))))
  have Ym : Measurable fun y => WildTangentStrip.tangentValue bt (Z y) := by
    unfold WildTangentStrip.tangentValue; fun_prop
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have mp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have sn := Real.sqrt_pos.mpr np
  have sm := Real.sqrt_pos.mpr mp
  set r := √(n : ℝ) / √(m : ℝ) with hr
  have rp : 0 < r := div_pos sn sm
  have r3 : r ≤ √3 := by
    rw [hr, ← Real.sqrt_div np.le, Real.sqrt_le_sqrt_iff (by norm_num)]
    rw [div_le_iff₀ mp]; exact_mod_cast card
  have key := tilted_stat_concentration μ Ym gm hg hb hcr hρ0 hρ' hm (mul_pos rp hh) (r * z)
  have sub : {x : Fin m → α | |WildTangentStrip.genericHalf n bt Z x - z| ≤ h} ⊆
      {x | |(∑ i, WildTangentStrip.tangentValue bt (Z (x i))) / √(m : ℝ) - r * z| ≤ r * h} := by
    intro x hx
    simp only [Set.mem_setOf_eq, WildTangentStrip.genericHalf] at hx ⊢
    have e : (∑ i, WildTangentStrip.tangentValue bt (Z (x i))) / √(m : ℝ) - r * z =
        r * ((∑ i, WildTangentStrip.tangentValue bt (Z (x i))) / √(n : ℝ) - z) := by
      rw [hr]; field_simp; ring_nf
    rw [e, abs_mul, abs_of_pos rp]
    exact mul_le_mul_of_nonneg_left hx rp.le
  refine (measureReal_mono sub (measure_ne_top _ _)).trans (key.trans ?_)
  gcongr

end Section813
end OrdinaryWildThreeHalves
