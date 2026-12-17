/-
  Quartic self-normalization terms.  On the same column event already
  required by w3H0_fluct they admit positive, additive fourth-moment widths.
-/
import SelfNormalized.Section816MeansRho

open MeasureTheory Real Finset
open WildCountSupport.Specification (correl)

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

variable {p k l N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {M κ K M₆ A B : ℝ}

def quarticHalf (N : ℕ) (j r : Fin p) (a : Rows k p) : ℝ :=
  16 * (∑ i, (a i j ^ 4 + a i r ^ 4 + 2)) / (N : ℝ) ^ 2

theorem quarticHalf_nonneg (N : ℕ) (j r : Fin p) (a : Rows k p) : 0 ≤ quarticHalf N j r a := by
  unfold quarticHalf
  positivity

theorem quarticHalf_measurable (N : ℕ) (j r : Fin p) :
    Measurable (quarticHalf (k := k) N j r) := by
  unfold quarticHalf
  fun_prop

theorem quarticHalf_mean (d : dataClass P M κ K) (h : HalfLaw P Q A B) (hk : k ≤ N)
    (j r : Fin p) : MeanLe (sample Q k) (quarticHalf N j r) (32 * A * (M + 1) / N) := by
  have hc : MeanLe (P : Measure (Vec p)) (fun _ => 2) 2 := ⟨integrable_const _, by simp⟩
  have hu := ((fourth_mean d j).add (fourth_mean d r)).add hc
  have z := h.rowSum (k := k) hu (fun _ => by positivity)
  refine ((z.scale (by norm_num : (0:ℝ) ≤ 16)).div (sq_nonneg (N : ℝ))).enlarge ?_
  by_cases hn : N = 0
  · simp [hn]
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn
  have hA := h.A0
  have hM : 0 ≤ M := (integral_nonneg (fun y : Vec p => show 0 ≤ y j ^ 4 by positivity)).trans
    (fourth_mean d j).le
  have hkn : (k : ℝ) ≤ N := by exact_mod_cast hk
  calc 16 * (k * (A * (M + M + 2))) / (N : ℝ) ^ 2 ≤
      16 * (N * (A * (M + M + 2))) / (N : ℝ) ^ 2 := by gcongr
    _ = _ := by field_simp; ring

theorem colA_fourth_le (hn : 0 < N) (x : Rows N p) (j : Fin p)
    (hm : |(∑ i, x i j) / N| ≤ 1) (hq : |Section811.Q0 x j j / N - 1| ≤ 1 / 12)
    (i : Fin N) :
    Section811.colA x j i ^ 4 ≤ 32 * (x i j ^ 4 + 1) / (N : ℝ) ^ 2 := by
  set D := ∑ i, Section811.dev x i j ^ 2
  set m := (∑ i, x i j) / N
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have e : Section811.Q0 x j j = D := by simp only [Section811.Q0, D, sq]
  rw [e] at hq
  have hd : (N : ℝ) / 2 ≤ D := by
    have h : 1 / 2 ≤ D / N := by linarith [(abs_le.mp hq).1]
    linarith [(le_div_iff₀ hN).mp h]
  have hd0 : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hm2 := pow_le_pow_left₀ (abs_nonneg m) hm 2
  rw [sq_abs, one_pow] at hm2
  have hs : (x i j - m) ^ 2 ≤ 2 * (x i j ^ 2 + 1) := by
    nlinarith only [hm2, sq_nonneg (x i j + m)]
  have h4 : (x i j - m) ^ 4 ≤ 8 * (x i j ^ 4 + 1) := by
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) hs 2, sq_nonneg (x i j ^ 2 - 1)]
  change ((x i j - m) / sqrt D) ^ 4 ≤ _
  rw [div_pow, show sqrt D ^ 4 = D ^ 2 by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul,
    Real.sq_sqrt hd0.le]]
  calc
    _ ≤ 8 * (x i j ^ 4 + 1) / ((N : ℝ) / 2) ^ 2 := by gcongr
    _ = _ := by ring

theorem P4_le_halves (hn : 0 < k + l) (x : Rows (k + l) p) (j r : Fin p)
    (hm : ∀ j, |(∑ i, x i j) / ((k + l : ℕ) : ℝ)| ≤ 1)
    (hq : ∀ j, |Section811.Q0 x j j / ((k + l : ℕ) : ℝ) - 1| ≤ 1 / 12) :
    P4 x j r ≤ quarticHalf (k + l) j r (WildTangentStrip.halves k l x).1 +
      quarticHalf (k + l) j r (WildTangentStrip.halves k l x).2 := by
  have ex : (∑ i, (x i j ^ 4 + x i r ^ 4 + 2)) =
      (∑ i, ((WildTangentStrip.halves k l x).1 i j ^ 4 +
        (WildTangentStrip.halves k l x).1 i r ^ 4 + 2)) +
      (∑ i, ((WildTangentStrip.halves k l x).2 i j ^ 4 +
        (WildTangentStrip.halves k l x).2 i r ^ 4 + 2)) :=
    Fin.sum_univ_add (fun i => x i j ^ 4 + x i r ^ 4 + 2)
  unfold P4 quarticHalf
  rw [← add_div, ← mul_add, ← ex, Finset.mul_sum, Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  have hj := colA_fourth_le hn x j (hm j) (hq j) i
  have hr := colA_fourth_le hn x r (hm r) (hq r) i
  have e : 16 * (x i j ^ 4 + x i r ^ 4 + 2) / ((k + l : ℕ) : ℝ) ^ 2 =
      (32 * (x i j ^ 4 + 1) / ((k + l : ℕ) : ℝ) ^ 2 +
       32 * (x i r ^ 4 + 1) / ((k + l : ℕ) : ℝ) ^ 2) / 2 := by ring
  rw [e]
  nlinarith only [hj, hr, sq_nonneg (Section811.colA x j i ^ 2 - Section811.colA x r i ^ 2)]

/-- The three half-width contributions to w3H0_fluct. -/
def centreHalf (N : ℕ) (P : ProbabilityMeasure (Vec p)) (H : Matrix (Fin p) (Fin p) ℝ)
    (W : AvgW p) (γ : ℝ) (a : Rows k p) : ℝ :=
  (∑ j, ∑ r, |H j r| * quadRhoHalf N P j r a) / 2 +
    W.half (N := N) (popTriple P) (correl P) a +
    (∑ j, ∑ r, |H j r| * (γ * quarticHalf N j r a)) / 2

def centrePrice (N : ℕ) (M M₆ A B : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (W : AvgW p) (γ : ℝ) : ℝ :=
  (∑ j, ∑ r, |H j r|) * ((1152 * M + 1600) * halfCost N A B) / 2 +
    W.halfPrice M M₆ (halfCost N A B) +
    (∑ j, ∑ r, |H j r|) * (γ * (32 * A * (M + 1) / N)) / 2

theorem centreHalf_nonneg (N : ℕ) (P : ProbabilityMeasure (Vec p))
    (H : Matrix (Fin p) (Fin p) ℝ) {W : AvgW p} (hw : W.Nonneg) {γ : ℝ} (hg : 0 ≤ γ)
    (a : Rows k p) : 0 ≤ centreHalf N P H W γ a := by
  unfold centreHalf
  refine add_nonneg (add_nonneg (div_nonneg ?_ two_pos.le) (AvgW.half_nonneg hw _ _ _))
    (div_nonneg ?_ two_pos.le)
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (abs_nonneg _) (quadRhoHalf_nonneg _ _ _ _ _)
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (abs_nonneg _) (mul_nonneg hg (quarticHalf_nonneg _ _ _ _))

theorem centreHalf_measurable (N : ℕ) (P : ProbabilityMeasure (Vec p))
    (H : Matrix (Fin p) (Fin p) ℝ) (W : AvgW p) (γ : ℝ) :
    Measurable (centreHalf (k := k) N P H W γ) := by
  unfold centreHalf
  refine Measurable.add (Measurable.add (Measurable.div_const ?_ _) (W.half_measurable _ _))
    (Measurable.div_const ?_ _)
  · exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun r _ =>
      measurable_const.mul (quadRhoHalf_measurable N P j r)
  · exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun r _ =>
      measurable_const.mul (measurable_const.mul (quarticHalf_measurable N j r))

theorem centreHalf_mean (d : Section811.dataClass6 P M κ K M₆) (h : HalfLaw P Q A B)
    (hk : k ≤ N) (H : Matrix (Fin p) (Fin p) ℝ) {W : AvgW p} (hw : W.Nonneg)
    {γ : ℝ} (hg : 0 ≤ γ) :
    MeanLe (sample Q k) (centreHalf N P H W γ) (centrePrice N M M₆ A B H W γ) := by
  have z₁ := MeanLe.sum univ fun j _ => MeanLe.sum univ fun r _ =>
    (quadRhoHalf_mean d.1 h hk j r).scale (abs_nonneg (H j r))
  have z₂ := MeanLe.sum univ fun j _ => MeanLe.sum univ fun r _ =>
    ((quarticHalf_mean d.1 h hk j r).scale hg).scale (abs_nonneg (H j r))
  simp only [← Finset.sum_mul] at z₁ z₂
  exact ((z₁.div two_pos.le).add (AvgW.half_mean d h hk hw)).add (z₂.div two_pos.le)

end OrdinaryWildThreeHalves.Section813
