/-
  §8.13, Lemma 8.13.2: transport of the conditional covariance width through the original
  boundary and averaging over the original witness.

  * `half_mean_dev`: a half mean minus a centre is `(n/|I|)` times the (W2) block average.
  * `cov_line_W2`: on regular scales, the (W12) covariance line bounds the standardized
    covariance deviation by `10K²(n/|I|)²` times the five squared block averages of the raw
    statistics plus the deterministic centring biases.
  * `transport_average`: any nonnegative parent width dominated pointwise by
    `c·W2Width + b` has witness-averaged tilted expectation at most `c·(witness bound) + b`.
-/
import SelfNormalized.Section813W12
import SelfNormalized.Section813Normalizers

noncomputable section

open MeasureTheory Real

namespace OrdinaryWildThreeHalves
namespace Section813

theorem half_mean_dev {α : Type*} {n : ℕ} (I : Finset (Fin n)) (hI : I.Nonempty) (f : α → ℝ)
    (c : ℝ) (x : Fin n → α) (hn : 0 < n) :
    (∑ i ∈ I, f (x i)) / I.card - c = (n / I.card) * blockAverage I (fun y => f y - c) x := by
  have hc : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold blockAverage
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp; ring

theorem five_sq_sub (a b : Fin 5 → ℝ) :
    ∑ k, (a k + b k) ^ 2 ≤ 2 * ∑ k, a k ^ 2 + 2 * ∑ k, b k ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (a k - b k)]

/-- **(W12) covariance line in (W2) units.** `hm k` are the five half means (cross
second, the two means, the two raw second averages), `E k` the corresponding population
centres used in (W2), `tg` the targets `(R, 0, 0, 1, 1)`, and `B k` the (W2) block
averages, with `hm k - E k = r * B k`. -/
theorem cov_line_W2 {R s0 S Mb r si sj : ℝ} (hm E B : Fin 5 → ℝ)
    (hs0 : 0 < s0) (hsi : s0 ≤ si) (hsj : s0 ≤ sj) (hSi : si ≤ S)
    (hqi : si ^ 2 = hm 3 - hm 1 ^ 2) (hqj : sj ^ 2 = hm 4 - hm 2 ^ 2)
    (hmi : |hm 1| ≤ Mb) (hmj : |hm 2| ≤ Mb) (hB : ∀ k, hm k - E k = r * B k) :
    let K := (1 + Mb + |R| * (1 + Mb) * (1 + S)) / s0 ^ 2
    |(hm 0 - hm 1 * hm 2) / (si * sj) - R| ^ 2 ≤
      10 * K ^ 2 * r ^ 2 * ∑ k, B k ^ 2 +
        10 * K ^ 2 * ((E 0 - R) ^ 2 + E 1 ^ 2 + E 2 ^ 2 + (E 3 - 1) ^ 2 + (E 4 - 1) ^ 2) := by
  intro K
  have h := (standardized_cov_deviation (cU := hm 0) (R := R) hs0 hsi hsj hSi hqi hqj hmi hmj).2
  refine h.trans ?_
  set tg : Fin 5 → ℝ := ![R, 0, 0, 1, 1]
  have hsum : (hm 0 - R) ^ 2 + hm 1 ^ 2 + hm 2 ^ 2 + (hm 3 - 1) ^ 2 + (hm 4 - 1) ^ 2 =
      ∑ k, (r * B k + (E k - tg k)) ^ 2 := by
    simp only [Fin.sum_univ_five, tg, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
      Matrix.cons_val_four]
    have h0 := hB 0; have h1 := hB 1; have h2 := hB 2; have h3 := hB 3; have h4 := hB 4
    rw [← h0, ← h1, ← h2, ← h3, ← h4]; ring
  have hb : ∑ k, (E k - tg k) ^ 2 =
      (E 0 - R) ^ 2 + E 1 ^ 2 + E 2 ^ 2 + (E 3 - 1) ^ 2 + (E 4 - 1) ^ 2 := by
    simp only [Fin.sum_univ_five, tg, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
      Matrix.cons_val_four]; ring
  have hrB : ∑ k, (r * B k) ^ 2 = r ^ 2 * ∑ k, B k ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have h2 := five_sq_sub (fun k => r * B k) (fun k => E k - tg k)
  rw [hsum]
  have hK : 0 ≤ 5 * K ^ 2 := by positivity
  calc 5 * K ^ 2 * ∑ k, (r * B k + (E k - tg k)) ^ 2
      ≤ 5 * K ^ 2 * (2 * ∑ k, (r * B k) ^ 2 + 2 * ∑ k, (E k - tg k) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hK
    _ = _ := by rw [hrB, hb]; ring

theorem seven_sq_sub (a b : Fin 7 → ℝ) :
    ∑ k, (a k + b k) ^ 2 ≤ 2 * ∑ k, a k ^ 2 + 2 * ∑ k, b k ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (a k - b k)]

/-- **(W12) cube line in (W2) units.** `hm` = (raw third, three means, three raw second
averages); targets `(μ, 0, 0, 0, 1, 1, 1)`. -/
theorem cube_line_W2 {μ xij xik xjk s0 S Mb X Mu r si sj sk : ℝ} (hm E B : Fin 7 → ℝ)
    (hs0 : 0 < s0) (hsi : s0 ≤ si) (hsj : s0 ≤ sj) (hsk : s0 ≤ sk) (hSi : si ≤ S) (hSj : sj ≤ S)
    (hqi : si ^ 2 = hm 4 - hm 1 ^ 2) (hqj : sj ^ 2 = hm 5 - hm 2 ^ 2)
    (hqk : sk ^ 2 = hm 6 - hm 3 ^ 2)
    (hmi : |hm 1| ≤ Mb) (hmj : |hm 2| ≤ Mb) (hmk : |hm 3| ≤ Mb)
    (hxij : |xij| ≤ X) (hxik : |xik| ≤ X) (hxjk : |xjk| ≤ X) (hμ : |μ| ≤ Mu)
    (hB : ∀ k, hm k - E k = r * B k) :
    let Kc := (1 + X + 2 * Mb ^ 2 + Mu * (1 + Mb) * (1 + S) ^ 2) / s0 ^ 3
    |(hm 0 - hm 1 * xjk - hm 2 * xik - hm 3 * xij + 2 * hm 1 * hm 2 * hm 3) / (si * sj * sk) - μ| ^ 2
      ≤ 14 * Kc ^ 2 * r ^ 2 * ∑ k, B k ^ 2 +
        14 * Kc ^ 2 * ((E 0 - μ) ^ 2 + E 1 ^ 2 + E 2 ^ 2 + E 3 ^ 2 +
          (E 4 - 1) ^ 2 + (E 5 - 1) ^ 2 + (E 6 - 1) ^ 2) := by
  intro Kc
  have h := standardized_cube_deviation (t := hm 0) hs0 hsi hsj hsk hSi hSj hqi hqj hqk
    hmi hmj hmk hxij hxik hxjk hμ
  refine h.trans ?_
  set tg : Fin 7 → ℝ := ![μ, 0, 0, 0, 1, 1, 1]
  have e7 : ∀ F : Fin 7 → ℝ, ∑ k, F k = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 := by
    intro F; simp [Fin.sum_univ_succ]; ring
  have hsum : (hm 0 - μ) ^ 2 + hm 1 ^ 2 + hm 2 ^ 2 + hm 3 ^ 2 + (hm 4 - 1) ^ 2 + (hm 5 - 1) ^ 2 +
      (hm 6 - 1) ^ 2 = ∑ k, (r * B k + (E k - tg k)) ^ 2 := by
    rw [e7]
    simp only [tg]
    have h0 := hB 0; have h1 := hB 1; have h2 := hB 2; have h3 := hB 3; have h4 := hB 4
    have h5 := hB 5; have h6 := hB 6
    rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
    simp
  have hb : ∑ k, (E k - tg k) ^ 2 = (E 0 - μ) ^ 2 + E 1 ^ 2 + E 2 ^ 2 + E 3 ^ 2 +
      (E 4 - 1) ^ 2 + (E 5 - 1) ^ 2 + (E 6 - 1) ^ 2 := by
    rw [e7]; simp [tg]
  have hrB : ∑ k, (r * B k) ^ 2 = r ^ 2 * ∑ k, B k ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have h2 := seven_sq_sub (fun k => r * B k) (fun k => E k - tg k)
  rw [hsum]
  have hK : 0 ≤ 7 * Kc ^ 2 := by positivity
  calc 7 * Kc ^ 2 * ∑ k, (r * B k + (E k - tg k)) ^ 2
      ≤ 7 * Kc ^ 2 * (2 * ∑ k, (r * B k) ^ 2 + 2 * ∑ k, (E k - tg k) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hK
    _ = _ := by rw [hrB, hb]; ring

section Transport

variable {p m m' : ℕ} (P : ProbabilityMeasure (Vec p)) {V Gs : ℝ} (wt : Fin m → ℝ)
  (f : Fin m → Vec p → ℝ) (wt' : Fin m' → ℝ) (g : Fin m' → Vec p → ℝ)
  (fm : ∀ k, Measurable (f k)) (fb : ∀ k x, |f k x| ≤ V)
  (gm : ∀ j, Measurable (g j)) (g0 : ∀ j x, 0 ≤ g j x) (gb : ∀ j x, |g j x| ≤ Gs)

include fm fb gm g0 gb in
/-- **Lemma 8.13.2, transport and original-witness averaging.** A nonnegative parent width
`Φ` (for instance a regular-scale indicator times a standardized deviation square, bounded via
`cov_line_W2`) that is dominated by `c · W2Width + b` inherits the witness-averaged tilted
expectation bound of (W9). -/
theorem transport_average [NeZero p] {M κ K τ L₀ lam : ℝ} (data : dataClass P M κ K)
    (hK : 0 < K) (hτ : 0 < τ) {n : ℕ} [NeZero n]
    (a : Fin p → ℝ) (hL₀ : L₀ ≤ 1) (cap : ∀ l (x : Vec p), |a l * cut τ (x l)| ≤ L₀)
    (ha : ∀ l, |a l| ≤ lam / √(n : ℝ)) (I : Finset (Fin n)) (hI : I.card ≤ n)
    {Wt Wt' G S2 L2 c b : ℝ} (hL2 : 0 ≤ L2) (hwt : ∀ k, 0 ≤ wt k) (hwt' : ∀ j, 0 ≤ wt' j)
    (hWt : ∑ k, wt k ≤ Wt) (hWt' : ∑ j, wt' j ≤ Wt')
    (hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2) (hS0 : 0 ≤ S2)
    (hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ G) (hG0 : 0 ≤ G) (hc : 0 ≤ c)
    (Φ : (Fin n → Vec p) → ℝ) (Φ0 : ∀ x, 0 ≤ Φ x)
    (hΦ : ∀ x, Φ x ≤ c * W2Width P L2 wt f wt' g I x + b) :
    (∑ l, ∫ x, Φ x ∂sample (rowTilt P (fun x => a l * cut τ (x l))
        (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l)) n) / p
      ≤ c * (L2 * Wt * (2 * exp (2 * L₀) * S2 / n + 4 * exp (2 * L₀) *
          (lam ^ 2 / n * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) +
            S2 * M * lam ^ 4 / n ^ 2)) + L2 / n * (Wt' * (exp (2 * L₀) * G))) + b := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  set Q : Fin p → ProbabilityMeasure (Vec p) := fun l => rowTilt P (fun x => a l * cut τ (x l))
    (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l) with hQ
  have base := witness_averaged_W2 P wt f wt' g fm fb gm g0 gb data hK hτ a hL₀ cap ha I hI
    hL2 hwt hwt' hWt hWt' hS hS0 hG hG0
  have step : ∀ l, ∫ x, Φ x ∂sample (Q l) n ≤
      c * ∫ x, W2Width P L2 wt f wt' g I x ∂sample (Q l) n + b := by
    intro l
    have hint := W2_integrable P wt f wt' g fm fb gm gb (L2 := L2) (Q l) I
    have hR : Integrable (fun x => c * W2Width P L2 wt f wt' g I x + b) (sample (Q l) n) :=
      (hint.const_mul c).add (integrable_const b)
    calc ∫ x, Φ x ∂sample (Q l) n
        ≤ ∫ x, (c * W2Width P L2 wt f wt' g I x + b) ∂sample (Q l) n :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall Φ0) hR
            (Filter.Eventually.of_forall hΦ)
      _ = c * ∫ x, W2Width P L2 wt f wt' g I x ∂sample (Q l) n + b := by
          rw [integral_add (hint.const_mul c) (integrable_const b), integral_const_mul,
            integral_const, measureReal_univ_eq_one, one_smul]
  have hsum : (∑ l, ∫ x, Φ x ∂sample (Q l) n) / p ≤
      c * ((∑ l, ∫ x, W2Width P L2 wt f wt' g I x ∂sample (Q l) n) / p) + b := by
    rw [div_le_iff₀ hp]
    have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => step l
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at this
    have e : (c * ((∑ l, ∫ x, W2Width P L2 wt f wt' g I x ∂sample (Q l) n) / p) + b) * p =
        c * ∑ l, ∫ x, W2Width P L2 wt f wt' g I x ∂sample (Q l) n + p * b := by
      field_simp; ring
    rw [e]; linarith
  refine hsum.trans ?_
  have := mul_le_mul_of_nonneg_left base hc
  linarith

end Transport

end Section813
end OrdinaryWildThreeHalves

namespace OrdinaryWildThreeHalves
namespace Section813

/-- The (W9) witness bound at unit weight is `O(1/n)` with `λ² = 1 + log p`. -/
theorem witness_bound_le {n p K S2 M τ Wt Wt' G L₀ : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hLp1 : 1 ≤ 1 + log p) (hLpp : 1 + log p ≤ p) (hτ : 0 < τ) (hτ2 : 1 + log p ≤ τ ^ 2)
    (hLn : (1 + log p) ^ 2 ≤ n) (hL₀ : L₀ ≤ 1) (hK : 0 ≤ K) (hS : 0 ≤ S2) (hM : 0 ≤ M)
    (hG : 0 ≤ G) (hWt : 0 ≤ Wt) (hWt' : 0 ≤ Wt') :
    1 * Wt * (2 * exp (2 * L₀) * S2 / n + 4 * exp (2 * L₀) *
        (√(1 + log p) ^ 2 / n * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) +
          S2 * M * √(1 + log p) ^ 4 / n ^ 2)) + 1 / n * (Wt' * (exp (2 * L₀) * G)) ≤
      (Wt * exp 2 * S2 * (2 + 8 * K + 12 * M) + Wt' * exp 2 * G) / n := by
  set Lp := 1 + log p
  have hl2 : √Lp ^ 2 = Lp := Real.sq_sqrt (by linarith)
  have hl4 : √Lp ^ 4 = Lp ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hl2]
  rw [hl2, hl4]
  have hE : exp (2 * L₀) ≤ exp 2 := exp_le_exp.mpr (by linarith)
  have hE0 : 0 ≤ exp (2 * L₀) := (exp_pos _).le
  have a1 : Lp / p ≤ 1 := (div_le_one hp).mpr hLpp
  have a2 : Lp / τ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hτ2
  have a3 : Lp ^ 2 / n ≤ 1 := (div_le_one hn).mpr hLn
  have hLp0 : 0 ≤ Lp := by linarith
  -- bracket ≤ (2K + 2M) S2 / n + S2 M / n
  have b1 : Lp / n * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) ≤ (2 * K * S2 + 2 * S2 * M) / n := by
    have e : Lp / n * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) =
        (2 * K * S2 * (Lp / p) + 2 * S2 * M * (Lp / τ ^ 2)) / n := by field_simp; ring
    rw [e]; apply div_le_div_of_nonneg_right _ hn.le
    have := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 2 * K * S2)
    have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 2 * S2 * M)
    linarith
  have b2 : S2 * M * Lp ^ 2 / n ^ 2 ≤ S2 * M / n := by
    have e : S2 * M * Lp ^ 2 / n ^ 2 = S2 * M * (Lp ^ 2 / n) / n := by ring
    rw [e]; apply div_le_div_of_nonneg_right _ hn.le
    have := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ S2 * M); linarith
  have hbr : 2 * exp (2 * L₀) * S2 / n + 4 * exp (2 * L₀) *
      (Lp / n * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) + S2 * M * Lp ^ 2 / n ^ 2) ≤
      exp 2 * S2 * (2 + 8 * K + 12 * M) / n := by
    have hin : Lp / n * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) + S2 * M * Lp ^ 2 / n ^ 2 ≤
        (2 * K * S2 + 3 * S2 * M) / n := by
      have : (2 * K * S2 + 2 * S2 * M) / n + S2 * M / n = (2 * K * S2 + 3 * S2 * M) / n := by ring
      linarith
    have h4 := mul_le_mul hE hin (by
      have : 0 ≤ Lp / n * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) := by positivity
      positivity) (exp_pos 2).le
    have h2 : 2 * exp (2 * L₀) * S2 / n ≤ 2 * exp 2 * S2 / n := by
      apply div_le_div_of_nonneg_right _ hn.le; nlinarith
    have e : exp 2 * S2 * (2 + 8 * K + 12 * M) / n =
        2 * exp 2 * S2 / n + 4 * (exp 2 * ((2 * K * S2 + 3 * S2 * M) / n)) := by ring
    rw [e]; nlinarith
  have hG2 : 1 / n * (Wt' * (exp (2 * L₀) * G)) ≤ Wt' * exp 2 * G / n := by
    rw [one_div_mul_eq_div]; apply div_le_div_of_nonneg_right _ hn.le
    have := mul_le_mul_of_nonneg_right hE hG
    have := mul_le_mul_of_nonneg_left this hWt'; linarith
  have := mul_le_mul_of_nonneg_left hbr hWt
  have e : (Wt * exp 2 * S2 * (2 + 8 * K + 12 * M) + Wt' * exp 2 * G) / n =
      Wt * (exp 2 * S2 * (2 + 8 * K + 12 * M) / n) + Wt' * exp 2 * G / n := by ring
  rw [e]; linarith

/-- **Lemma 8.13.2 in rank units.** After the conditional (W11) average and the (W12)
transport, the global width `Ψ` is bounded on the parent by
`L²(Φ₁ + a₁/n) + w²(Φ₂ + a₂/D) + (L²/n) a₃`, where the covariance and cube parent widths `Φᵢ`
are dominated by unit-weight (W2) widths. Averaged over the original witness, its tilted mean
is at most `C D²/n` with `w² = L³/n`, `L ≤ D ≤ n`. -/
theorem lemma_8_13_2_rate [NeZero p] {M κ K τ L₀ : ℝ} (P : ProbabilityMeasure (Vec p))
    (data : dataClass P M κ K) (hK : 0 < K) (hτ : 0 < τ) {n : ℕ} [NeZero n]
    (a : Fin p → ℝ) (hL₀ : L₀ ≤ 1) (cap : ∀ l (x : Vec p), |a l * cut τ (x l)| ≤ L₀)
    (ha : ∀ l, |a l| ≤ √(1 + log p) / √(n : ℝ)) (I : Finset (Fin n)) (hI : I.card ≤ n)
    (hτ2 : 1 + log p ≤ τ ^ 2) (hLn : (1 + log p) ^ 2 ≤ n)
    {m₁ m₁' m₂ m₂' : ℕ} {V₁ G₁ V₂ G₂ : ℝ}
    (wt₁ : Fin m₁ → ℝ) (f₁ : Fin m₁ → Vec p → ℝ) (wt₁' : Fin m₁' → ℝ) (g₁ : Fin m₁' → Vec p → ℝ)
    (fm₁ : ∀ k, Measurable (f₁ k)) (fb₁ : ∀ k x, |f₁ k x| ≤ V₁)
    (gm₁ : ∀ j, Measurable (g₁ j)) (g0₁ : ∀ j x, 0 ≤ g₁ j x) (gb₁ : ∀ j x, |g₁ j x| ≤ G₁)
    (wt₂ : Fin m₂ → ℝ) (f₂ : Fin m₂ → Vec p → ℝ) (wt₂' : Fin m₂' → ℝ) (g₂ : Fin m₂' → Vec p → ℝ)
    (fm₂ : ∀ k, Measurable (f₂ k)) (fb₂ : ∀ k x, |f₂ k x| ≤ V₂)
    (gm₂ : ∀ j, Measurable (g₂ j)) (g0₂ : ∀ j x, 0 ≤ g₂ j x) (gb₂ : ∀ j x, |g₂ j x| ≤ G₂)
    {Wt₁ Wt₁' Wt₂ Wt₂' Gm₁ Gm₂ S₁ S₂ : ℝ}
    (hwt₁ : ∀ k, 0 ≤ wt₁ k) (hwt₁' : ∀ j, 0 ≤ wt₁' j) (hWt₁ : ∑ k, wt₁ k ≤ Wt₁)
    (hWt₁' : ∑ j, wt₁' j ≤ Wt₁')
    (hwt₂ : ∀ k, 0 ≤ wt₂ k) (hwt₂' : ∀ j, 0 ≤ wt₂' j) (hWt₂ : ∑ k, wt₂ k ≤ Wt₂)
    (hWt₂' : ∑ j, wt₂' j ≤ Wt₂')
    (hS₁ : ∀ k, (∫ y, f₁ k y ^ 2 ∂(P : Measure (Vec p))) ≤ S₁) (hS₁0 : 0 ≤ S₁)
    (hG₁ : ∀ j, (∫ y, g₁ j y ∂(P : Measure (Vec p))) ≤ Gm₁) (hG₁0 : 0 ≤ Gm₁)
    (hS₂ : ∀ k, (∫ y, f₂ k y ^ 2 ∂(P : Measure (Vec p))) ≤ S₂) (hS₂0 : 0 ≤ S₂)
    (hG₂ : ∀ j, (∫ y, g₂ j y ∂(P : Measure (Vec p))) ≤ Gm₂) (hG₂0 : 0 ≤ Gm₂)
    {L D w2 c₁ c₂ b₁ b₂ a₁ a₂ a₃ β₁ β₂ : ℝ} (hL : 1 ≤ L) (hLD : L ≤ D) (hDn : D ≤ n)
    (hw : w2 = L ^ 3 / n) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₃ : 0 ≤ a₃) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hb₁ : b₁ ≤ β₁ / n) (hb₂ : b₂ ≤ β₂ / D)
    (Φ₁ Φ₂ Ψ : (Fin n → Vec p) → ℝ) (Φ₁0 : ∀ x, 0 ≤ Φ₁ x) (Φ₂0 : ∀ x, 0 ≤ Φ₂ x)
    (Ψ0 : ∀ x, 0 ≤ Ψ x) (Φ₁m : Measurable Φ₁) (Φ₂m : Measurable Φ₂)
    (hΦ₁ : ∀ x, Φ₁ x ≤ c₁ * W2Width P 1 wt₁ f₁ wt₁' g₁ I x + b₁)
    (hΦ₂ : ∀ x, Φ₂ x ≤ c₂ * W2Width P 1 wt₂ f₂ wt₂' g₂ I x + b₂)
    (hΨ : ∀ x, Ψ x ≤ L ^ 2 * (Φ₁ x + a₁ / n) + w2 * (Φ₂ x + a₂ / D) + L ^ 2 / n * a₃) :
    (∑ l, ∫ x, Ψ x ∂sample (rowTilt P (fun x => a l * cut τ (x l))
        (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l)) n) / p
      ≤ ((c₁ * (Wt₁ * exp 2 * S₁ * (2 + 8 * K + 12 * M) + Wt₁' * exp 2 * Gm₁) + β₁ + a₁) +
          (c₂ * (Wt₂ * exp 2 * S₂ * (2 + 8 * K + 12 * M) + Wt₂' * exp 2 * Gm₂) + β₂ + a₂) +
          a₃) * D ^ 2 / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hD : 0 < D := by linarith
  have hM0 : 0 ≤ M := le_trans (integral_nonneg fun _ => by positivity)
    ((data.1 (0 : Fin p)).2.2.2 : (∫ x, x 0 ^ 4 ∂(P : Measure (Vec p))) ≤ M)
  have hLp1 : 1 ≤ 1 + log (p : ℝ) := by have := log_nonneg hp1; linarith
  have hLpp : 1 + log (p : ℝ) ≤ p := by have := log_le_sub_one_of_pos hp; linarith
  have hWt₁0 : 0 ≤ Wt₁ := le_trans (Finset.sum_nonneg fun k _ => hwt₁ k) hWt₁
  have hWt₁'0 : 0 ≤ Wt₁' := le_trans (Finset.sum_nonneg fun j _ => hwt₁' j) hWt₁'
  have hWt₂0 : 0 ≤ Wt₂ := le_trans (Finset.sum_nonneg fun k _ => hwt₂ k) hWt₂
  have hWt₂'0 : 0 ≤ Wt₂' := le_trans (Finset.sum_nonneg fun j _ => hwt₂' j) hWt₂'
  set Q : Fin p → ProbabilityMeasure (Vec p) := fun l => rowTilt P (fun x => a l * cut τ (x l))
    (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l) with hQ
  set ω₁ := Wt₁ * exp 2 * S₁ * (2 + 8 * K + 12 * M) + Wt₁' * exp 2 * Gm₁
  set ω₂ := Wt₂ * exp 2 * S₂ * (2 + 8 * K + 12 * M) + Wt₂' * exp 2 * Gm₂
  have hω₁ : 0 ≤ ω₁ := by positivity
  have hω₂ : 0 ≤ ω₂ := by positivity
  have T₁ := transport_average P wt₁ f₁ wt₁' g₁ fm₁ fb₁ gm₁ g0₁ gb₁ data hK hτ a hL₀ cap ha I hI
    zero_le_one hwt₁ hwt₁' hWt₁ hWt₁' hS₁ hS₁0 hG₁ hG₁0 hc₁ Φ₁ Φ₁0 hΦ₁
  have T₂ := transport_average P wt₂ f₂ wt₂' g₂ fm₂ fb₂ gm₂ g0₂ gb₂ data hK hτ a hL₀ cap ha I hI
    zero_le_one hwt₂ hwt₂' hWt₂ hWt₂' hS₂ hS₂0 hG₂ hG₂0 hc₂ Φ₂ Φ₂0 hΦ₂
  have B₁ := witness_bound_le hn hp hLp1 hLpp hτ hτ2 hLn hL₀ hK.le hS₁0 hM0 hG₁0 hWt₁0 hWt₁'0
  have B₂ := witness_bound_le hn hp hLp1 hLpp hτ hτ2 hLn hL₀ hK.le hS₂0 hM0 hG₂0 hWt₂0 hWt₂'0
  -- averaged parent widths
  set A₁ := (∑ l, ∫ x, Φ₁ x ∂sample (Q l) n) / p
  set A₂ := (∑ l, ∫ x, Φ₂ x ∂sample (Q l) n) / p
  have hA₁ : A₁ ≤ (c₁ * ω₁ + β₁) / n := by
    have := mul_le_mul_of_nonneg_left B₁ hc₁
    have e : (c₁ * ω₁ + β₁) / n = c₁ * (ω₁ / n) + β₁ / n := by ring
    rw [e]; linarith
  have hA₂ : A₂ ≤ (c₂ * ω₂ + β₂) / D := by
    have := mul_le_mul_of_nonneg_left B₂ hc₂
    have h1 : ω₂ / n ≤ ω₂ / D := div_le_div_of_nonneg_left hω₂ hD hDn
    have h2 := mul_le_mul_of_nonneg_left h1 hc₂
    have e : (c₂ * ω₂ + β₂) / D = c₂ * (ω₂ / D) + β₂ / D := by ring
    rw [e]; linarith
  -- integrability of Φᵢ is not needed: integrate the dominating right side
  have step : ∀ l, ∫ x, Ψ x ∂sample (Q l) n ≤
      L ^ 2 * (∫ x, Φ₁ x ∂sample (Q l) n + a₁ / n) + w2 * (∫ x, Φ₂ x ∂sample (Q l) n + a₂ / D) +
        L ^ 2 / n * a₃ := by
    intro l
    have i₁ := W2_integrable P wt₁ f₁ wt₁' g₁ fm₁ fb₁ gm₁ gb₁ (L2 := 1) (Q l) I
    have i₂ := W2_integrable P wt₂ f₂ wt₂' g₂ fm₂ fb₂ gm₂ gb₂ (L2 := 1) (Q l) I
    have j₁ : Integrable Φ₁ (sample (Q l) n) := by
      refine Integrable.mono' ((i₁.const_mul c₁).add (integrable_const b₁))
        Φ₁m.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Φ₁0 x)]; exact hΦ₁ x
    have j₂ : Integrable Φ₂ (sample (Q l) n) := by
      refine Integrable.mono' ((i₂.const_mul c₂).add (integrable_const b₂))
        Φ₂m.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Φ₂0 x)]; exact hΦ₂ x
    have jR : Integrable (fun x => L ^ 2 * (Φ₁ x + a₁ / n) + w2 * (Φ₂ x + a₂ / D) +
        L ^ 2 / n * a₃) (sample (Q l) n) :=
      (((j₁.add (integrable_const _)).const_mul _).add
        ((j₂.add (integrable_const _)).const_mul _)).add (integrable_const _)
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall Ψ0) jR
      (Filter.Eventually.of_forall hΨ)).trans_eq ?_
    have hfun : (fun x => L ^ 2 * (Φ₁ x + a₁ / n) + w2 * (Φ₂ x + a₂ / D) + L ^ 2 / n * a₃) =
        fun x => (L ^ 2 * Φ₁ x + w2 * Φ₂ x) + (L ^ 2 * (a₁ / n) + w2 * (a₂ / D) + L ^ 2 / n * a₃) := by
      funext x; ring
    rw [hfun, integral_add (f := fun x => L ^ 2 * Φ₁ x + w2 * Φ₂ x)
        ((j₁.const_mul _).add (j₂.const_mul _)) (integrable_const _),
      integral_add (f := fun x => L ^ 2 * Φ₁ x) (g := fun x => w2 * Φ₂ x)
        (j₁.const_mul _) (j₂.const_mul _), integral_const_mul, integral_const_mul]
    simp only [integral_const, measureReal_univ_eq_one, one_smul]
    ring
  have hsum : (∑ l, ∫ x, Ψ x ∂sample (Q l) n) / p ≤
      L ^ 2 * (A₁ + a₁ / n) + w2 * (A₂ + a₂ / D) + L ^ 2 / n * a₃ := by
    rw [div_le_iff₀ hp]
    have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => step l
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at this
    have e : (L ^ 2 * (A₁ + a₁ / n) + w2 * (A₂ + a₂ / D) + L ^ 2 / n * a₃) * p =
        L ^ 2 * (∑ l, ∫ x, Φ₁ x ∂sample (Q l) n + p * (a₁ / n)) +
        w2 * (∑ l, ∫ x, Φ₂ x ∂sample (Q l) n + p * (a₂ / D)) + p * (L ^ 2 / n * a₃) := by
      simp only [A₁, A₂]; field_simp; ring
    rw [e]; linarith
  refine hsum.trans ?_
  have hw0 : 0 ≤ w2 := by rw [hw]; positivity
  have k₁ : L ^ 2 * (A₁ + a₁ / n) ≤ L ^ 2 * ((c₁ * ω₁ + β₁ + a₁) / n) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg L)
    have : (c₁ * ω₁ + β₁ + a₁) / n = (c₁ * ω₁ + β₁) / n + a₁ / n := by ring
    linarith
  have k₂ : w2 * (A₂ + a₂ / D) ≤ w2 * ((c₂ * ω₂ + β₂ + a₂) / D) := by
    apply mul_le_mul_of_nonneg_left _ hw0
    have : (c₂ * ω₂ + β₂ + a₂) / D = (c₂ * ω₂ + β₂) / D + a₂ / D := by ring
    linarith
  have R := w11_rank_algebra hn hL hLD hw (by positivity : 0 ≤ c₁ * ω₁ + β₁ + a₁)
    (by positivity : 0 ≤ c₂ * ω₂ + β₂ + a₂) ha₃
  linarith

end Section813
end OrdinaryWildThreeHalves
