/-
  §8.13 of the manuscript: bounding the widths after both inversions.

  This file starts the formalization of Lemma 8.13.1 (moment bounds under an original coordinate
  tilt), building on the tilt infrastructure of the verified Theorem 4.1 development
  (`rowTilt`, `tilted_expectation_bound`, `linear_tilt_drift`, `ret_half_centered_square`).

  Proved here, with no `sorry`:
  * `tilted_half_centered_square`: the half-sample second-moment bound (W9) for a bounded
    statistic under a row tilt with exponent `a · v`: fluctuation `O(1/n)` plus the squared
    first-order drift of (W8);
  * `tilted_half_centered_square_rate`: with `a = s/√n`, `|s| ≤ λ`, the bound is
    `C (1 + λ²)/n`, i.e. `O(L/n)` at the worst witness, as in the first lines of (W9);
  * `tilt_mean_expansion`: the first-order tilt drift with its covariance coefficient,
    `|E_Q f − m_P| ≤ e^L (|a| |Cov_P(f, v)| + 2V a² E v²)` ((W8));
  * `spectral_covariance_sum`: `Σ_l (E[g Y_l])² ≤ K E g²` under `dataClass` (the spectral step
    `sup_{‖b‖=1} E[Y_iY_j bᵀY] ≤ (E Y_i²Y_j²)^{1/2} √K` in the proof of Lemma 8.13.1);
  * `averaged_drift_square`: drifts `≤ κ_l/√n` with `Σ_l κ_l² ≤ B` average over the crossing
    coordinate to at most `B/(n p)`;
  * `gate_fail_of_expected_width`: Markov for the fixed-margin gate of Step 3, giving the
    `gate_fail` field of `DoubleWild.SignedInputs` from an expected width `O(r)`.
-/
import SelfNormalized.DoubleWild

open MeasureTheory Real

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section813

variable {α : Type*} [MeasurableSpace α]

theorem integrable_of_abs_le (μ : Measure α) [IsFiniteMeasure μ] {g : α → ℝ} (gm : Measurable g)
    {C : ℝ} (hb : ∀ x, |g x| ≤ C) : Integrable g μ :=
  (integrable_const C).mono' gm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)

theorem blockAverage_measurable {n : ℕ} (I : Finset (Fin n)) {f : α → ℝ} (fm : Measurable f) :
    Measurable (blockAverage (n := n) I f) := by
  unfold blockAverage
  exact (Finset.measurable_sum _ fun i _ => fm.comp (measurable_pi_apply i)).div_const _

omit [MeasurableSpace α] in
theorem abs_blockAverage_le {n : ℕ} (I : Finset (Fin n)) {f : α → ℝ} {V : ℝ}
    (fb : ∀ x, |f x| ≤ V) (x : Fin n → α) : |blockAverage I f x| ≤ I.card * V / n := by
  unfold blockAverage
  rw [abs_div, Nat.abs_cast]
  gcongr
  calc |∑ i ∈ I, f (x i)| ≤ ∑ i ∈ I, |f (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ I, V := Finset.sum_le_sum fun i _ => fb _
    _ = I.card * V := by simp

omit [MeasurableSpace α] in
theorem blockAverage_shift {n : ℕ} [NeZero n] (I : Finset (Fin n)) (f : α → ℝ) (m m' : ℝ)
    (x : Fin n → α) :
    blockAverage I (fun y => f y - m) x =
      blockAverage I (fun y => f y - m') x + (I.card : ℝ) / n * (m' - m) := by
  unfold blockAverage
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- **(W8)–(W9) for one half-average under a coordinate tilt** (Lemma 8.13.1).
Let `Q` be the row law `P` tilted by `exp(a · v)` with `|a · v| ≤ L`, and let `f` be a bounded
row statistic with `P`-mean `m_P`. For any half `I` of the rows, the half-average of `f − m_P`
(divisor `n`, as in the paper) satisfies
`E_Q[(Ā_I)²] ≤ 2 e^{2L} E_P f² / n + 2 (e^{2L} |a| (Var_P f + E_P v²)/2)²`.
The first term is the fluctuation, the second the squared first-order drift in (W8). -/
theorem tilted_half_centered_square (P : ProbabilityMeasure α) (f v : α → ℝ)
    (fm : Measurable f) (vm : Measurable v) {a L V W : ℝ} (fb : ∀ x, |f x| ≤ V)
    (vb : ∀ x, |v x| ≤ W) (cap : ∀ x, |a * v x| ≤ L) {n : ℕ} [NeZero n]
    (I : Finset (Fin n)) (hI : I.card ≤ n) :
    (∫ x, (blockAverage I (fun y => f y - ∫ z, f z ∂(P : Measure α)) x) ^ 2
        ∂sample (rowTilt P (fun x => a * v x) (measurable_const.mul vm) cap) n) ≤
      2 * (exp (2 * L) * ∫ y, f y ^ 2 ∂(P : Measure α)) / n +
      2 * (exp (2 * L) * |a| * (((∫ y, (f y - ∫ z, f z ∂(P : Measure α)) ^ 2 ∂(P : Measure α)) +
        ∫ y, v y ^ 2 ∂(P : Measure α)) / 2)) ^ 2 := by
  set Q := rowTilt P (fun x => a * v x) (measurable_const.mul vm) cap with hQ
  set mP := ∫ z, f z ∂(P : Measure α) with hmP
  set mQ := ∫ z, f z ∂(Q : Measure α) with hmQ
  set D := exp (2 * L) * |a| * (((∫ y, (f y - mP) ^ 2 ∂(P : Measure α)) +
        ∫ y, v y ^ 2 ∂(P : Measure α)) / 2) with hD
  -- integrability facts
  have fP : Integrable f (P : Measure α) := integrable_of_abs_le _ fm fb
  have fQ : Integrable f (Q : Measure α) := integrable_of_abs_le _ fm fb
  have f2P : Integrable (fun y => f y ^ 2) (P : Measure α) :=
    integrable_of_abs_le _ (fm.pow_const 2) (C := V ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (fb x) 2
  -- the drift `mQ − mP`
  have hmPabs : |mP| ≤ V := by
    rw [hmP]
    calc |∫ z, f z ∂(P : Measure α)| ≤ ∫ z, |f z| ∂(P : Measure α) := abs_integral_le_integral_abs
      _ ≤ ∫ _z, V ∂(P : Measure α) :=
          integral_mono fP.abs (integrable_const V) fun z => fb z
      _ = V := by simp
  have fcb : ∀ x, |f x - mP| ≤ 2 * V := fun x => by
    have := abs_sub (f x) mP; linarith [fb x]
  have zero : (∫ x, (f x - mP) ∂(P : Measure α)) = 0 := by
    rw [integral_sub fP (integrable_const mP)]; simp [hmP]
  have drift := linear_tilt_drift P (fun x => f x - mP) v (fm.sub measurable_const) vm fcb vb cap zero
  have hdriftEq : (∫ x, (f x - mP) ∂(Q : Measure α)) = mQ - mP := by
    rw [integral_sub fQ (integrable_const mP)]; simp [hmQ]
  have hdrift : |mQ - mP| ≤ D := by
    rw [← hdriftEq]; exact drift
  -- the fluctuation under `Q`
  have secQ : (∫ y, f y ^ 2 ∂(Q : Measure α)) ≤ exp (2 * L) * ∫ y, f y ^ 2 ∂(P : Measure α) :=
    tilted_expectation_bound P (measurable_const.mul vm) cap f2P fun _ => sq_nonneg _
  have fluct := ret_half_centered_square Q f fm fb secQ I
  -- pointwise split and integration
  set A := blockAverage I (fun y => f y - mQ) with hA
  set c := (I.card : ℝ) / n * (mQ - mP) with hc
  have hsplit : ∀ x, blockAverage I (fun y => f y - mP) x = A x + c := fun x =>
    blockAverage_shift I f mP mQ x
  have hcn : (I.card : ℝ) / n ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))]
    exact_mod_cast hI
  have hc2 : c ^ 2 ≤ D ^ 2 := by
    rw [hc, mul_pow]
    have h0 : 0 ≤ (I.card : ℝ) / n := by positivity
    have h1 : ((I.card : ℝ) / n) ^ 2 ≤ 1 := by nlinarith
    have h2 : (mQ - mP) ^ 2 ≤ D ^ 2 := by
      have := abs_le.mp hdrift
      nlinarith [abs_nonneg (mQ - mP)]
    nlinarith [sq_nonneg (mQ - mP)]
  have Ameas : Measurable A := blockAverage_measurable I (fm.sub measurable_const)
  have hmQabs : |mQ| ≤ V := by
    rw [hmQ]
    calc |∫ z, f z ∂(Q : Measure α)| ≤ ∫ z, |f z| ∂(Q : Measure α) := abs_integral_le_integral_abs
      _ ≤ ∫ _z, V ∂(Q : Measure α) :=
          integral_mono fQ.abs (integrable_const V) fun z => fb z
      _ = V := by simp
  have fqb : ∀ x, |f x - mQ| ≤ 2 * V := fun x => by
    have := abs_sub (f x) mQ; linarith [fb x]
  have Abd : ∀ x, |A x| ≤ I.card * (2 * V) / n := abs_blockAverage_le I fqb
  have A2int : Integrable (fun x => A x ^ 2) (sample Q n) :=
    integrable_of_abs_le _ (Ameas.pow_const 2) (C := (I.card * (2 * V) / n) ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (Abd x) 2
  have lhsint : Integrable (fun x => (A x + c) ^ 2) (sample Q n) :=
    integrable_of_abs_le _ ((Ameas.add measurable_const).pow_const 2)
      (C := (I.card * (2 * V) / n + |c|) ^ 2) fun x => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_add (A x) c).trans (add_le_add_right (Abd x) _)) 2
  calc (∫ x, (blockAverage I (fun y => f y - mP) x) ^ 2 ∂sample Q n)
      = ∫ x, (A x + c) ^ 2 ∂sample Q n := by simp only [hsplit]
    _ ≤ ∫ x, (2 * A x ^ 2 + 2 * c ^ 2) ∂sample Q n := by
        apply integral_mono lhsint ((A2int.const_mul 2).add (integrable_const _))
        intro x
        show (A x + c) ^ 2 ≤ 2 * A x ^ 2 + 2 * c ^ 2
        nlinarith [sq_nonneg (A x - c)]
    _ = 2 * (∫ x, A x ^ 2 ∂sample Q n) + 2 * c ^ 2 := by
        rw [integral_add (A2int.const_mul 2) (integrable_const _), integral_const_mul]
        simp
    _ ≤ 2 * (exp (2 * L) * ∫ y, f y ^ 2 ∂(P : Measure α)) / n + 2 * D ^ 2 := by
        have : (∫ x, A x ^ 2 ∂sample Q n) ≤ (exp (2 * L) * ∫ y, f y ^ 2 ∂(P : Measure α)) / n :=
          fluct
        have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
        rw [mul_div_assoc]
        linarith

/-- **(W9) at scale `L/n`.** With the tilt coefficient `a = s/√n` of Lemma 8.13.1
(`|s| ≤ λ`, so `|a| ≤ λ/√n`), the bound of `tilted_half_centered_square` is at most
`2 e^{2L}(E_P f² + λ² ((Var_P f + E_P v²)/2)² e^{2L})/n`. -/
theorem tilted_half_centered_square_rate (P : ProbabilityMeasure α) (f v : α → ℝ)
    (fm : Measurable f) (vm : Measurable v) {a L V W lam : ℝ} (fb : ∀ x, |f x| ≤ V)
    (vb : ∀ x, |v x| ≤ W) (cap : ∀ x, |a * v x| ≤ L) {n : ℕ} [NeZero n]
    (I : Finset (Fin n)) (hI : I.card ≤ n) (ha : |a| ≤ lam / √(n : ℝ)) :
    (∫ x, (blockAverage I (fun y => f y - ∫ z, f z ∂(P : Measure α)) x) ^ 2
        ∂sample (rowTilt P (fun x => a * v x) (measurable_const.mul vm) cap) n) ≤
      2 * exp (2 * L) * ((∫ y, f y ^ 2 ∂(P : Measure α)) + exp (2 * L) * lam ^ 2 *
        (((∫ y, (f y - ∫ z, f z ∂(P : Measure α)) ^ 2 ∂(P : Measure α)) +
          ∫ y, v y ^ 2 ∂(P : Measure α)) / 2) ^ 2) / n := by
  have base := tilted_half_centered_square P f v fm vm fb vb cap I hI
  set S := (((∫ y, (f y - ∫ z, f z ∂(P : Measure α)) ^ 2 ∂(P : Measure α)) +
          ∫ y, v y ^ 2 ∂(P : Measure α)) / 2) with hS
  set F2 := ∫ y, f y ^ 2 ∂(P : Measure α)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn.le
  have ha2 : a ^ 2 ≤ lam ^ 2 / n := by
    have h0 : 0 ≤ |a| := abs_nonneg a
    have : |a| ^ 2 ≤ (lam / √(n : ℝ)) ^ 2 := pow_le_pow_left₀ h0 ha 2
    rwa [sq_abs, div_pow, hsq] at this
  have hE : 0 < exp (2 * L) := exp_pos _
  have key : (exp (2 * L) * |a| * S) ^ 2 ≤ exp (2 * L) ^ 2 * S ^ 2 * (lam ^ 2 / n) := by
    rw [mul_pow, mul_pow, sq_abs]
    have : 0 ≤ exp (2 * L) ^ 2 * S ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ha2 this]
  calc _ ≤ 2 * (exp (2 * L) * F2) / n + 2 * (exp (2 * L) * |a| * S) ^ 2 := base
    _ ≤ 2 * (exp (2 * L) * F2) / n + 2 * (exp (2 * L) ^ 2 * S ^ 2 * (lam ^ 2 / n)) := by
        linarith
    _ = 2 * exp (2 * L) * (F2 + exp (2 * L) * lam ^ 2 * S ^ 2) / n := by
        field_simp; ring

/-- **First-order tilt drift with its covariance coefficient** ((W8), first two displays).
For the row tilt `exp(a·v)` with `|a v| ≤ L ≤ 1` and a bounded statistic `f` with `P`-mean `m_P`,
`|E_Q f − m_P| ≤ e^L (|a| · |E_P[(f − m_P) v]| + 2V a² E_P v²)`.
The leading term is the covariance `a · Cov_P(f, v)`, which is what sums over the crossing
coordinate through the spectral bound (`spectral_covariance_sum`). -/
theorem tilt_mean_expansion (P : ProbabilityMeasure α) (f v : α → ℝ) (fm : Measurable f)
    (vm : Measurable v) {a L V W : ℝ} (fb : ∀ x, |f x| ≤ V) (vb : ∀ x, |v x| ≤ W)
    (cap : ∀ x, |a * v x| ≤ L) (hL : L ≤ 1) :
    |(∫ x, f x ∂(rowTilt P (fun x => a * v x) (measurable_const.mul vm) cap : Measure α)) -
        ∫ x, f x ∂(P : Measure α)| ≤
      exp L * (|a| * |∫ x, (f x - ∫ z, f z ∂(P : Measure α)) * v x ∂(P : Measure α)| +
        2 * V * (a ^ 2 * ∫ x, v x ^ 2 ∂(P : Measure α))) := by
  set μ : Measure α := (P : Measure α)
  set mP := ∫ z, f z ∂μ with hmP
  set Z := ∫ x, exp (a * v x) ∂μ with hZ
  have hcap := fun x => abs_le.mp (cap x)
  have gm : Measurable fun x => a * v x := measurable_const.mul vm
  have em : Measurable fun x => exp (a * v x) := measurable_exp.comp gm
  have eb : ∀ x, |exp (a * v x)| ≤ exp L := fun x => by
    rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (hcap x).2
  have eint : Integrable (fun x => exp (a * v x)) μ := integrable_of_abs_le μ em eb
  have fint : Integrable f μ := integrable_of_abs_le μ fm fb
  have hmPabs : |mP| ≤ V := by
    calc |∫ z, f z ∂μ| ≤ ∫ z, |f z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _z, V ∂μ := integral_mono fint.abs (integrable_const V) fun z => fb z
      _ = V := by simp [μ]
  have fcb : ∀ x, |f x - mP| ≤ 2 * V := fun x => by
    have := abs_sub (f x) mP; linarith [fb x]
  have Zlow : exp (-L) ≤ Z := by
    have := integral_mono (integrable_const (μ := μ) (exp (-L))) eint
      (fun x => exp_le_exp.mpr (by linarith [(hcap x).1]))
    simpa [μ] using this
  have Zpos : 0 < Z := lt_of_lt_of_le (exp_pos _) Zlow
  have Zinv : 1 / Z ≤ exp L := by
    rw [div_le_iff₀ Zpos]
    have := mul_le_mul_of_nonneg_left Zlow (exp_pos L).le
    rwa [← exp_add, add_neg_cancel, exp_zero] at this
  -- exact representation of the drift
  have hQ : (∫ x, f x ∂(rowTilt P (fun x => a * v x) gm cap : Measure α)) =
      (1 / Z) * ∫ x, exp (a * v x) * f x ∂μ := by
    show (∫ x, f x ∂(μ.tilted fun x => a * v x)) = _
    rw [integral_tilted, ← integral_const_mul]
    congr 1; ext x; simp only [smul_eq_mul]; rw [hZ]; ring
  have efint : Integrable (fun x => exp (a * v x) * (f x - mP)) μ :=
    integrable_of_abs_le μ (em.mul (fm.sub measurable_const)) (C := exp L * (2 * V)) fun x => by
      rw [abs_mul]; exact mul_le_mul (eb x) (fcb x) (abs_nonneg _) (exp_pos _).le
  have hdiff : (1 / Z) * (∫ x, exp (a * v x) * f x ∂μ) - mP =
      (1 / Z) * ∫ x, exp (a * v x) * (f x - mP) ∂μ := by
    have e1 : (∫ x, exp (a * v x) * (f x - mP) ∂μ) =
        (∫ x, exp (a * v x) * f x ∂μ) - mP * Z := by
      have h1 : Integrable (fun x => exp (a * v x) * f x) μ :=
        integrable_of_abs_le μ (em.mul fm) (C := exp L * V) fun x => by
          rw [abs_mul]; exact mul_le_mul (eb x) (fb x) (abs_nonneg _) (exp_pos _).le
      simp_rw [mul_sub]
      rw [integral_sub h1 (eint.mul_const mP), integral_mul_const, hZ]; ring
    rw [e1]; field_simp; ring
  -- Taylor remainder
  set r := fun x => exp (a * v x) - 1 - a * v x with hr
  have rb : ∀ x, |r x| ≤ a ^ 2 * v x ^ 2 := fun x => by
    have := abs_exp_sub_one_sub_id_le ((cap x).trans hL)
    simpa [hr, mul_pow] using this
  have v2int : Integrable (fun x => v x ^ 2) μ :=
    integrable_of_abs_le μ (vm.pow_const 2) (C := W ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (vb x) 2
  have fvint : Integrable (fun x => (f x - mP) * v x) μ :=
    integrable_of_abs_le μ ((fm.sub measurable_const).mul vm) (C := 2 * V * W) fun x => by
      rw [abs_mul]; exact mul_le_mul (fcb x) (vb x) (abs_nonneg _) (by linarith [abs_nonneg (f x - mP), fcb x])
  have rm : Measurable r := ((em.sub measurable_const).sub gm)
  have rfint : Integrable (fun x => r x * (f x - mP)) μ :=
    integrable_of_abs_le μ (rm.mul (fm.sub measurable_const))
      (C := (exp L + 1 + L) * (2 * V)) fun x => by
        rw [abs_mul]
        have hrx : |r x| ≤ exp L + 1 + L := by
          calc |r x| = |exp (a * v x) - 1 - a * v x| := rfl
            _ ≤ |exp (a * v x)| + 1 + |a * v x| := by
                have h1 := abs_sub (exp (a * v x) - 1) (a * v x)
                have h2 := abs_sub (exp (a * v x)) 1
                simp only [abs_one] at h2
                linarith
            _ ≤ exp L + 1 + L := by linarith [eb x, cap x]
        exact mul_le_mul hrx (fcb x) (abs_nonneg _) ((abs_nonneg _).trans hrx)
  have split : (∫ x, exp (a * v x) * (f x - mP) ∂μ) =
      a * (∫ x, (f x - mP) * v x ∂μ) + ∫ x, r x * (f x - mP) ∂μ := by
    have pw : ∀ x, exp (a * v x) * (f x - mP) =
        (f x - mP) + a * ((f x - mP) * v x) + r x * (f x - mP) := fun x => by
      simp only [hr]; ring
    simp_rw [pw]
    have I1 : Integrable (fun x => f x - mP) μ := fint.sub (integrable_const mP)
    have I2 : Integrable (fun x => a * ((f x - mP) * v x)) μ := fvint.const_mul a
    have I12 : Integrable (fun x => f x - mP + a * ((f x - mP) * v x)) μ := I1.add I2
    rw [integral_add I12 rfint, integral_add I1 I2, integral_sub fint (integrable_const mP),
      integral_const_mul]
    simp [μ, hmP]
  have rbound : |∫ x, r x * (f x - mP) ∂μ| ≤ 2 * V * (a ^ 2 * ∫ x, v x ^ 2 ∂μ) := by
    calc |∫ x, r x * (f x - mP) ∂μ| ≤ ∫ x, |r x * (f x - mP)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, 2 * V * (a ^ 2 * v x ^ 2) ∂μ := by
          apply integral_mono rfint.abs ((v2int.const_mul _).const_mul _)
          intro x
          show |r x * (f x - mP)| ≤ 2 * V * (a ^ 2 * v x ^ 2)
          rw [abs_mul]
          have h1 := rb x; have h2 := fcb x
          have : 0 ≤ a ^ 2 * v x ^ 2 := by positivity
          nlinarith [abs_nonneg (r x), abs_nonneg (f x - mP)]
      _ = 2 * V * (a ^ 2 * ∫ x, v x ^ 2 ∂μ) := by rw [integral_const_mul, integral_const_mul]
  rw [hQ, hdiff, split, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Z)]
  have tri : |a * (∫ x, (f x - mP) * v x ∂μ) + ∫ x, r x * (f x - mP) ∂μ| ≤
      |a| * |∫ x, (f x - mP) * v x ∂μ| + 2 * V * (a ^ 2 * ∫ x, v x ^ 2 ∂μ) := by
    have := abs_add (a * (∫ x, (f x - mP) * v x ∂μ)) (∫ x, r x * (f x - mP) ∂μ)
    rw [abs_mul] at this; linarith
  have nn : 0 ≤ |a| * |∫ x, (f x - mP) * v x ∂μ| + 2 * V * (a ^ 2 * ∫ x, v x ^ 2 ∂μ) :=
    (abs_nonneg _).trans tri
  calc 1 / Z * |a * (∫ x, (f x - mP) * v x ∂μ) + ∫ x, r x * (f x - mP) ∂μ|
      ≤ 1 / Z * (|a| * |∫ x, (f x - mP) * v x ∂μ| + 2 * V * (a ^ 2 * ∫ x, v x ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left tri (by positivity)
    _ ≤ exp L * (|a| * |∫ x, (f x - mP) * v x ∂μ| + 2 * V * (a ^ 2 * ∫ x, v x ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_right Zinv nn

/-- **The spectral step in the proof of Lemma 8.13.1.** Under `dataClass` (upper spectral bound
`E(zᵀY)² ≤ K‖z‖²`), for every bounded statistic `g`, the covariances `c_l = E[g Y_l]` with all
coordinates satisfy `Σ_l c_l² ≤ K E g²`. This is the bound
`(Σ_l μ_ijl²)^{1/2} = sup_{‖b‖=1} E[Y_iY_j bᵀY] ≤ (E Y_i²Y_j²)^{1/2} √K`. -/
theorem spectral_covariance_sum {p : ℕ} (P : ProbabilityMeasure (Vec p)) {M κ K V : ℝ}
    (data : dataClass P M κ K) (hK : 0 < K) (g : Vec p → ℝ) (gm : Measurable g)
    (gb : ∀ x, |g x| ≤ V) :
    ∑ l, (∫ x, g x * x l ∂(P : Measure (Vec p))) ^ 2 ≤ K * ∫ x, g x ^ 2 ∂(P : Measure (Vec p)) := by
  set μ : Measure (Vec p) := (P : Measure (Vec p))
  set c : Fin p → ℝ := fun l => ∫ x, g x * x l ∂μ with hc
  set S := ∑ l, c l ^ 2 with hS
  set Y : Vec p → ℝ := fun x => ∑ l, c l * x l with hY
  -- integrability from the fourth moments
  have x4 : ∀ l, Integrable (fun x : Vec p => x l ^ 4) μ := fun l => (data.1 l).2.2.1
  have xm : ∀ l, Measurable (fun x : Vec p => x l) := fun l => measurable_pi_apply l
  have x2 : ∀ l, Integrable (fun x : Vec p => x l ^ 2) μ := fun l =>
    ((integrable_const (1 : ℝ)).add (x4 l)).mono' ((xm l).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        show ‖x l ^ 2‖ ≤ 1 + x l ^ 4
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (x l ^ 2 - 1)])
  have x1 : ∀ l, Integrable (fun x : Vec p => x l) μ := fun l =>
    ((integrable_const (1 : ℝ)).add (x2 l)).mono' (xm l).aestronglyMeasurable
      (ae_of_all _ fun x => by
        show ‖x l‖ ≤ 1 + x l ^ 2
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|x l| - 1), sq_abs (x l), abs_nonneg (x l)])
  have xx : ∀ l m, Integrable (fun x : Vec p => x l * x m) μ := fun l m =>
    (((x2 l).add (x2 m)).div_const 2).mono' ((xm l).mul (xm m)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        show ‖x l * x m‖ ≤ (x l ^ 2 + x m ^ 2) / 2
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|x l| - |x m|), sq_abs (x l), sq_abs (x m)])
  have gx : ∀ l, Integrable (fun x : Vec p => g x * x l) μ := fun l =>
    ((x1 l).abs.const_mul V).mono' (gm.mul (xm l)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (gb x) (abs_nonneg _))
  have g2 : Integrable (fun x => g x ^ 2) μ := integrable_of_abs_le μ (gm.pow_const 2)
    (C := V ^ 2) fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (gb x) 2
  have Yint : Integrable Y μ := integrable_finset_sum _ fun l _ => (x1 l).const_mul (c l)
  have gY : Integrable (fun x => g x * Y x) μ := by
    have : (fun x => g x * Y x) = fun x => ∑ l, c l * (g x * x l) := by
      ext x; simp only [hY, Finset.mul_sum]; congr 1; ext l; ring
    rw [this]; exact integrable_finset_sum _ fun l _ => (gx l).const_mul (c l)
  have Y2 : Integrable (fun x => Y x ^ 2) μ := by
    have : (fun x => Y x ^ 2) = fun x => ∑ l, ∑ m, c l * c m * (x l * x m) := by
      ext x; simp only [hY]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    rw [this]
    exact integrable_finset_sum _ fun l _ => integrable_finset_sum _ fun m _ =>
      (xx l m).const_mul _
  -- the three integrals
  have EgY : (∫ x, g x * Y x ∂μ) = S := by
    have : (fun x => g x * Y x) = fun x => ∑ l, c l * (g x * x l) := by
      ext x; simp only [hY, Finset.mul_sum]; congr 1; ext l; ring
    rw [this, integral_finset_sum _ fun l _ => (gx l).const_mul (c l)]
    simp only [integral_const_mul, hS, sq]
    rfl
  have EY2 : (∫ x, Y x ^ 2 ∂μ) ≤ K * S := by
    have := (data.2 c).2
    simpa [hY, hS, μ] using this
  -- quadratic trick with t = 1/K
  set t := 1 / K
  have nonneg : 0 ≤ ∫ x, (g x - t * Y x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have expand : (∫ x, (g x - t * Y x) ^ 2 ∂μ) =
      (∫ x, g x ^ 2 ∂μ) - 2 * t * (∫ x, g x * Y x ∂μ) + t ^ 2 * ∫ x, Y x ^ 2 ∂μ := by
    have pw : (fun x => (g x - t * Y x) ^ 2) =
        fun x => g x ^ 2 - 2 * t * (g x * Y x) + t ^ 2 * Y x ^ 2 := by ext x; ring
    have J1 : Integrable (fun x => 2 * t * (g x * Y x)) μ := gY.const_mul _
    have J2 : Integrable (fun x => t ^ 2 * Y x ^ 2) μ := Y2.const_mul _
    have J12 : Integrable (fun x => g x ^ 2 - 2 * t * (g x * Y x)) μ := g2.sub J1
    rw [pw, integral_add J12 J2, integral_sub g2 J1, integral_const_mul, integral_const_mul]
  rw [expand, EgY] at nonneg
  have ht : 0 < t := by positivity
  have h1 : t ^ 2 * (∫ x, Y x ^ 2 ∂μ) ≤ t ^ 2 * (K * S) :=
    mul_le_mul_of_nonneg_left EY2 (by positivity)
  have htK : t * K = 1 := by field_simp [t]
  have htt : t ^ 2 * (K * S) = t * S := by
    calc t ^ 2 * (K * S) = t * (t * K) * S := by ring
      _ = t * S := by rw [htK, mul_one]
  have : S * t ≤ ∫ x, g x ^ 2 ∂μ := by linarith
  calc S = S * t * K := by rw [mul_assoc, htK, mul_one]
    _ ≤ (∫ x, g x ^ 2 ∂μ) * K := mul_le_mul_of_nonneg_right this hK.le
    _ = K * ∫ x, g x ^ 2 ∂μ := by ring

/-- **Averaging over the crossing coordinate** (proof of Lemma 8.13.1). If the drift at witness
`l` is at most `κ_l / √n` and `Σ_l κ_l² ≤ B` (the spectral bound gives `Σ_l R_il² ≤ K²` and
`Σ_l μ_ijl² ≤ M K`), then the witness-averaged squared drift is at most `B/(n p)`, which is
`O(1/n)` and gains the factor `p⁻¹` over the worst witness. -/
theorem averaged_drift_square {p : ℕ} [NeZero p] {n : ℕ} [NeZero n] (d κ : Fin p → ℝ) {B : ℝ}
    (hd : ∀ l, |d l| ≤ κ l / √(n : ℝ)) (hB : ∑ l, κ l ^ 2 ≤ B) :
    (∑ l, d l ^ 2) / p ≤ B / (n * p) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn.le
  have each : ∀ l, d l ^ 2 ≤ κ l ^ 2 / n := fun l => by
    have h0 : 0 ≤ κ l / √(n : ℝ) := (abs_nonneg _).trans (hd l)
    have := pow_le_pow_left₀ (abs_nonneg _) (hd l) 2
    rwa [sq_abs, div_pow, hsq] at this
  have hsum : ∑ l, d l ^ 2 ≤ (∑ l, κ l ^ 2) / n := by
    rw [Finset.sum_div]; exact Finset.sum_le_sum fun l _ => each l
  rw [div_le_div_iff₀ hp (by positivity)]
  have : (∑ l, d l ^ 2) * n ≤ B := by
    rw [le_div_iff₀ hn] at hsum; linarith
  nlinarith

/-- **The fixed-margin gate of §8.13, Step 3.** If the positive width `Λ` has expectation at most
`C r` (which Lemma 8.13.1 gives for the widths (W2)), then the gate `G = {Λ < m}` fails with
probability at most `(C/m) r`. This is the `gate_fail` field of `DoubleWild.SignedInputs`
with `Cg = C/m`. -/
theorem gate_fail_of_expected_width {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Λ : Ω → ℝ) (h0 : ∀ x, 0 ≤ Λ x) (hint : Integrable Λ μ)
    {m C r : ℝ} (hm : 0 < m) (hE : (∫ x, Λ x ∂μ) ≤ C * r) :
    μ.real {x | Λ x < m}ᶜ ≤ C / m * r := by
  have hset : {x | Λ x < m}ᶜ = {x | m ≤ Λ x} := by ext x; simp
  rw [hset]
  have := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hint m
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

end Section813
end OrdinaryWildThreeHalves
