/-
  Deterministic reduction of the block conditions of the population sieve to one entrywise bound
  on the sample correlation of the kept columns:
  * `gram_le_entry`: entrywise `ε` on a `K`-block gives Gram discrepancy `≤ K² ε`;
  * `liftCov_entry_le`: the lifted covariance differs from the sample correlation entrywise by at
    most `|m₃||s|√M₁ + |m₄−1|s²M₁/4` (column sizes `colA² ≤ M₁`);
  * `block_window`: a global population window `κ|u|² ≤ |A''ᵀu|² ≤ K|u|²` restricts to blocks;
  * `sieve_blocks_of_entry`, `lift_blocks_of_entry`, `sparse_gram_of_entry`: the inputs `hblock`
    (of `exactRest_le_pop`), `hpop`/`hgramP` and `hgram` (of `hJ_of_data_pop`).
-/
import SelfNormalized.Section814PopSieve

open Real Finset MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open SelfNormalized.GaussianOrthant

variable {n p : ℕ}

theorem gram_le_entry {K : ℕ} (S R : Matrix (Fin K) (Fin K) ℝ) {ε : ℝ}
    (h : ∀ i j, |S i j - R i j| ≤ ε) : gramDiscrepancy S R ≤ (K : ℝ) ^ 2 * ε := by
  unfold gramDiscrepancy
  calc ∑ i, ∑ j, |S i j - R i j| ≤ ∑ _i : Fin K, ∑ _j : Fin K, ε :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = (K : ℝ) ^ 2 * ε := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- The sample correlation of two columns. -/
def corrS (y : Rows n p) (j l : Fin p) : ℝ := ∑ i, colA y j i * colA y l i

/-- **Lifted covariance against the sample correlation.** -/
theorem liftCov_entry_le (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (j l : Fin p)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hMj : ∀ i, colA y j i ^ 2 ≤ M₁) (hMl : ∀ i, colA y l i ^ 2 ≤ M₁)
    (hDj : 0 < ∑ i, dev y i j ^ 2) (hDl : 0 < ∑ i, dev y i l ^ 2) :
    |liftCovG ν y s j l - corrS y j l| ≤
      |∫ w, w ^ 3 ∂(ν : Measure ℝ)| * |s| * Real.sqrt M₁ +
        |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s ^ 2 * M₁ / 4) := by
  set m3 := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  set m4 := ∫ w, w ^ 4 ∂(ν : Measure ℝ)
  set A := liftA y (id : Fin p → Fin p)
  set R := liftR y (id : Fin p → Fin p) s
  have hA : ∀ a i, A a i = colA y a i := fun a i => rfl
  have hR : ∀ a i, |R a i| ≤ |s| / 2 * A a i ^ 2 := fun a i => liftR_abs_le y s id a i
  have hAj : ∀ i, |A j i| ≤ Real.sqrt M₁ := fun i => by
    rw [hA]; exact Real.abs_le_sqrt (hMj i)
  have hAl : ∀ i, |A l i| ≤ Real.sqrt M₁ := fun i => by
    rw [hA]; exact Real.abs_le_sqrt (hMl i)
  have hsj : ∑ i, A j i ^ 2 = 1 := by simp only [hA]; exact colA_sq_sum y j hDj
  have hsl : ∑ i, A l i ^ 2 = 1 := by simp only [hA]; exact colA_sq_sum y l hDl
  have e : liftCovG ν y s j l - corrS y j l =
      m3 * ∑ i, (A j i * R l i + R j i * A l i) + (m4 - 1) * ∑ i, R j i * R l i := by
    simp only [liftCovG, liftCov, corrS, ← hA]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have b1 : |∑ i, A j i * R l i| ≤ |s| / 2 * Real.sqrt M₁ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |A j i * R l i| ≤ ∑ i, Real.sqrt M₁ * (|s| / 2 * A l i ^ 2) :=
          Finset.sum_le_sum fun i _ => by
            rw [abs_mul]; exact mul_le_mul (hAj i) (hR l i) (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = |s| / 2 * Real.sqrt M₁ := by rw [← Finset.mul_sum, ← Finset.mul_sum, hsl]; ring
  have b2 : |∑ i, R j i * A l i| ≤ |s| / 2 * Real.sqrt M₁ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |R j i * A l i| ≤ ∑ i, Real.sqrt M₁ * (|s| / 2 * A j i ^ 2) :=
          Finset.sum_le_sum fun i _ => by
            rw [abs_mul, mul_comm]; exact mul_le_mul (hAl i) (hR j i) (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = |s| / 2 * Real.sqrt M₁ := by rw [← Finset.mul_sum, ← Finset.mul_sum, hsj]; ring
  have b3 : |∑ i, R j i * R l i| ≤ s ^ 2 * M₁ / 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |R j i * R l i| ≤ ∑ i, (|s| / 2 * M₁) * (|s| / 2 * A l i ^ 2) :=
          Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            refine mul_le_mul ((hR j i).trans ?_) (hR l i) (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left (by rw [hA]; exact hMj i) (by positivity)
      _ = s ^ 2 * M₁ / 4 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsl, ← sq_abs s]; ring
  have b12 : |∑ i, (A j i * R l i + R j i * A l i)| ≤ |s| * Real.sqrt M₁ := by
    rw [Finset.sum_add_distrib]
    refine (abs_add _ _).trans ?_
    linarith
  rw [e]
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left b12 (abs_nonneg m3)
  have h2 := mul_le_mul_of_nonneg_left b3 (abs_nonneg (m4 - 1))
  nlinarith [h1, h2]

/-- Extension of a block vector by zero. -/
def extJ {K : ℕ} (e : Fin K → Fin p) (z : Fin K → ℝ) : Fin p → ℝ :=
  fun j => ∑ a, if e a = j then z a else 0

theorem extJ_lin {K : ℕ} (e : Fin K → Fin p) (z : Fin K → ℝ) (c : Fin p → ℝ) :
    ∑ j, extJ e z j * c j = ∑ a, z a * c (e a) := by
  unfold extJ
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (e a)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem extJ_sq {K : ℕ} (e : Fin K → Fin p) (he : Function.Injective e) (z : Fin K → ℝ) :
    ∑ j, extJ e z j ^ 2 = ∑ a, z a ^ 2 := by
  have hpt : ∀ j, extJ e z j ^ 2 = ∑ a, if e a = j then z a ^ 2 else 0 := fun j => by
    unfold extJ
    by_cases h : ∃ a, e a = j
    · obtain ⟨a, rfl⟩ := h
      rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
      · simp
      · intro b _ hb; have hne : e b ≠ e a := fun h' => hb (he h'); simp [hne]
      · simp
      · intro b _ hb; have hne : e b ≠ e a := fun h' => hb (he h'); simp [hne]
      · simp
    · push_neg at h
      simp [h]
  simp only [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (e a)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem bil_popBlock (A'' : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (z : Fin J.card → ℝ) :
    bil (popBlock A'' J) z z = ∑ m, (∑ j, extJ (enumJ J) z j * A'' j m) ^ 2 := by
  have e1 : ∀ m, ∑ j, extJ (enumJ J) z j * A'' j m = ∑ a, z a * A'' (enumJ J a) m :=
    fun m => extJ_lin (enumJ J) z (fun j => A'' j m)
  simp only [e1]
  rw [quad_rows A'' (enumJ J) z]
  unfold bil qf popBlock
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Block window from the global population window.** -/
theorem block_window (A'' : Matrix (Fin p) (Fin p) ℝ) {κ K : ℝ}
    (hlo : ∀ u : Fin p → ℝ, κ * ∑ j, u j ^ 2 ≤ ∑ m, (∑ j, u j * A'' j m) ^ 2)
    (hhi : ∀ u : Fin p → ℝ, ∑ m, (∑ j, u j * A'' j m) ^ 2 ≤ K * ∑ j, u j ^ 2)
    (J : Finset (Fin p)) (z : Fin J.card → ℝ) :
    κ * (∑ i, (z i) ^ 2) ≤ bil (popBlock A'' J) z z ∧
      bil (popBlock A'' J) z z ≤ K * (∑ i, (z i) ^ 2) := by
  rw [bil_popBlock, ← extJ_sq (enumJ J) (enumJ_inj J) z]
  exact ⟨hlo _, hhi _⟩

/-- **Sieve blocks** (`hblock` of `exactRest_le_pop`) from the entrywise correlation bound. -/
theorem sieve_blocks_of_entry (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ)
    (S : Finset (Fin p)) (A' A'' : Matrix (Fin p) (Fin p) ℝ)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l) {κ K ε M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hlo : ∀ u : Fin p → ℝ, κ * ∑ j, u j ^ 2 ≤ ∑ m, (∑ j, u j * A'' j m) ^ 2)
    (hhi : ∀ u : Fin p → ℝ, ∑ m, (∑ j, u j * A'' j m) ^ 2 ≤ K * ∑ j, u j ^ 2)
    (hM : ∀ j ∈ S, ∀ i, colA y j i ^ 2 ≤ M₁) (hD : ∀ j ∈ S, 0 < ∑ i, dev y i j ^ 2)
    (hcorr : ∀ j ∈ S, ∀ l ∈ S, |corrS y j l - ∑ m, A'' j m * A'' l m| ≤ ε)
    (U : Finset (Fin p)) (hU : U ⊆ S) :
    (∀ x, κ * (∑ i, (x i) ^ 2) ≤ bil (popBlock A'' U) x x) ∧
    (∀ x, bil (popBlock A'' U) x x ≤ K * (∑ i, (x i) ^ 2)) ∧
    gramDiscrepancy (popBlock A' U) (popBlock A'' U) ≤ (U.card : ℝ) ^ 2 *
      (|∫ w, w ^ 3 ∂(ν : Measure ℝ)| * |s| * Real.sqrt M₁ +
        |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s ^ 2 * M₁ / 4) + ε) := by
  refine ⟨fun x => (block_window A'' hlo hhi U x).1, fun x => (block_window A'' hlo hhi U x).2, ?_⟩
  refine gram_le_entry _ _ fun a b => ?_
  have ha : enumJ U a ∈ S := hU (Finset.orderEmbOfFin_mem U rfl a)
  have hb : enumJ U b ∈ S := hU (Finset.orderEmbOfFin_mem U rfl b)
  simp only [popBlock]
  rw [hA']
  have h1 := liftCov_entry_le ν y s (enumJ U a) (enumJ U b) hM₁ (hM _ ha) (hM _ hb) (hD _ ha) (hD _ hb)
  have h2 := hcorr _ ha _ hb
  calc _ = |(liftCovG ν y s (enumJ U a) (enumJ U b) - corrS y (enumJ U a) (enumJ U b)) +
        (corrS y (enumJ U a) (enumJ U b) - ∑ m, A'' (enumJ U a) m * A'' (enumJ U b) m)| := by ring_nf
    _ ≤ _ := (abs_add _ _).trans (by linarith)

/-- **Lift blocks** (`hgramP` of `hJ_of_data_pop`) from the entrywise correlation bound. -/
theorem lift_blocks_of_entry (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ)
    (S : Finset (Fin p)) (A'' : Matrix (Fin p) (Fin p) ℝ) {ε M₁ : ℝ} (hM₁ : 0 ≤ M₁) (v : ℝ)
    (hv : 0 ≤ v)
    (hM : ∀ j ∈ S, ∀ i, colA y j i ^ 2 ≤ M₁) (hD : ∀ j ∈ S, 0 < ∑ i, dev y i j ^ 2)
    (hcorr : ∀ j ∈ S, ∀ l ∈ S, |corrS y j l - ∑ m, A'' j m * A'' l m| ≤ ε)
    (J : Finset (Fin p)) (hJ : J ⊆ S) :
    gramDiscrepancy (regCov (liftCov ν (liftA y (enumJ J)) (liftR y (enumJ J) s)) v)
        (popBlock A'' J) ≤ (J.card : ℝ) ^ 2 *
      (|∫ w, w ^ 3 ∂(ν : Measure ℝ)| * |s| * Real.sqrt M₁ +
        |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s ^ 2 * M₁ / 4) + ε + v) := by
  refine gram_le_entry _ _ fun a b => ?_
  have ha : enumJ J a ∈ S := hJ (Finset.orderEmbOfFin_mem J rfl a)
  have hb : enumJ J b ∈ S := hJ (Finset.orderEmbOfFin_mem J rfl b)
  simp only [popBlock, regCov]
  rw [liftCov_enum]
  have h1 := liftCov_entry_le ν y s (enumJ J a) (enumJ J b) hM₁ (hM _ ha) (hM _ hb) (hD _ ha) (hD _ hb)
  have h2 := hcorr _ ha _ hb
  have h3 : |(if a = b then v else 0)| ≤ v := by split_ifs <;> simp [abs_of_nonneg hv, hv]
  calc _ = |(liftCovG ν y s (enumJ J a) (enumJ J b) - corrS y (enumJ J a) (enumJ J b)) +
        (corrS y (enumJ J a) (enumJ J b) - ∑ m, A'' (enumJ J a) m * A'' (enumJ J b) m) +
        (if a = b then v else 0)| := by ring_nf
    _ ≤ _ := (abs_add_three _ _ _).trans (by linarith)

/-- **Sparse Gram window** (`hgram` of `hJ_of_data_pop`) from the entrywise correlation bound. -/
theorem sparse_gram_of_entry (y : Rows n p) (S : Finset (Fin p)) (A'' : Matrix (Fin p) (Fin p) ℝ)
    {κ K ε : ℝ}
    (hlo : ∀ u : Fin p → ℝ, κ * ∑ j, u j ^ 2 ≤ ∑ m, (∑ j, u j * A'' j m) ^ 2)
    (hhi : ∀ u : Fin p → ℝ, ∑ m, (∑ j, u j * A'' j m) ^ 2 ≤ K * ∑ j, u j ^ 2)
    (hcorr : ∀ j ∈ S, ∀ l ∈ S, |corrS y j l - ∑ m, A'' j m * A'' l m| ≤ ε)
    (J : Finset (Fin p)) (hJ : J ⊆ S) (x : Fin J.card → ℝ) :
    (κ - (J.card : ℝ) ^ 2 * ε) * ∑ l, x l ^ 2 ≤ ∑ i, (∑ l, x l * colA y (enumJ J l) i) ^ 2 ∧
      ∑ i, (∑ l, x l * colA y (enumJ J l) i) ^ 2 ≤ (K + (J.card : ℝ) ^ 2 * ε) * ∑ l, x l ^ 2 := by
  set C : Matrix (Fin J.card) (Fin J.card) ℝ := fun a b => corrS y (enumJ J a) (enumJ J b)
  have hq : ∑ i, (∑ l, x l * colA y (enumJ J l) i) ^ 2 = bil C x x := by
    unfold bil
    simp only [C, corrS, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hg : gramDiscrepancy C (popBlock A'' J) ≤ (J.card : ℝ) ^ 2 * ε :=
    gram_le_entry _ _ fun a b => by
      have ha : enumJ J a ∈ S := hJ (Finset.orderEmbOfFin_mem J rfl a)
      have hb : enumJ J b ∈ S := hJ (Finset.orderEmbOfFin_mem J rfl b)
      exact hcorr _ ha _ hb
  have hE := gram_form_error C (popBlock A'' J) x
  have he : energy x = ∑ l, x l ^ 2 := rfl
  have he0 : 0 ≤ ∑ l, x l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : |bil C x x - bil (popBlock A'' J) x x| ≤ (J.card : ℝ) ^ 2 * ε * ∑ l, x l ^ 2 := by
    rw [← he]; exact hE.trans (mul_le_mul_of_nonneg_right hg (by rw [he]; exact he0))
  have hw := block_window A'' hlo hhi J x
  rw [hq]
  constructor
  · nlinarith [(abs_le.1 h1).1, hw.1]
  · nlinarith [(abs_le.1 h1).2, hw.2]

/-- The canonical per-intersection lift error. -/
def liftErrC (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ) (J : Finset (Fin p)) : ℝ :=
  |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹' orthant (fun _ => s)) -
    edgeWd ν d y s J|

set_option maxHeartbeats 4000000 in
/-- **`exactRest` from data conditions.** The strip-free sieve error with the canonical lift
errors, bounded through the population sieve from: an entrywise bound `ε` on the sample correlation
of the kept columns against the population factor `A''` (window `[κ_P, K_P]`), column sizes `M₁, m₄`,
the scalar conditions of `hJ_of_data_pop` and the block-comparison price. -/
theorem exactRest_data {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) {d : ℕ} {θ T c u₁ : ℝ} (y : Rows n (p + 1)) (s : ℝ) (S : Finset (Fin (p + 1)))
    (k : ℕ) (hd : 1 ≤ d) (hθ : 1 ≤ θ) (hc : 0 < c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (v : ℝ≥0) (hv : v ≠ 0) (A' A'' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hκ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l)
    {lamP KP σ0' η' δ' δ ε : ℝ} (hlP : 0 < lamP) (hKP : 0 < KP)
    (hlo : ∀ u : Fin (p + 1) → ℝ, lamP * ∑ j, u j ^ 2 ≤ ∑ m, (∑ j, u j * A'' j m) ^ 2)
    (hhi : ∀ u : Fin (p + 1) → ℝ, ∑ m, (∑ j, u j * A'' j m) ^ 2 ≤ KP * ∑ j, u j ^ 2)
    (hσ0' : 0 < σ0') (hdiag' : ∀ j, σ0' ^ 2 ≤ ∑ m, A'' j m ^ 2) (ep' : 0 < η') (hδ' : 0 < δ')
    (central' : η' ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A'' id g j ≤ s - δ'})
    (hε : 0 ≤ ε) (hcorr : ∀ j ∈ S, ∀ l ∈ S, |corrS y j l - ∑ m, A'' j m * A'' l m| ≤ ε)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 16)
    (hD : ∀ j ∈ S, 0 < ∑ i, dev y i j ^ 2) {M₁ m₄ : ℝ} (hM₁ : 0 < M₁) (hm₄ : 0 < m₄)
    (hM : ∀ j ∈ S, ∀ i, colA y j i ^ 2 ≤ M₁) (h4 : ∀ j ∈ S, ∑ i, colA y j i ^ 4 ≤ m₄)
    (hdisc : ((2 * (k + 1) : ℕ) : ℝ) ^ 2 *
      (|∫ w, w ^ 3 ∂(ν : Measure ℝ)| * |s| * Real.sqrt M₁ +
        |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s ^ 2 * M₁ / 4) + ε + v) ≤ δ * lamP)
    (hprice : ∀ K : ℕ, K ≤ 2 * (k + 1) → 16 * δ * ((lamP⁻¹ * ((K : ℝ) * (|s| + 1) ^ 2)) / 2 +
      K * Real.log (Real.sqrt (π / (KP⁻¹ / 2))) + 2 * (K : ℝ) * Real.log (Real.sqrt 2)) ≤ 1)
    (hcg : 0 < c * (2 * π ^ 2 * (lamP - ((k + 1 : ℕ) : ℝ) ^ 2 * ε)))
    (lam Λ r : ℕ → ℝ)
    (hlamK : ∀ K : ℕ, lam K = (lamP - ((k + 1 : ℕ) : ℝ) ^ 2 * ε) / 2 -
      (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 * ((|s| / 2) ^ 2 * ((K : ℝ) ^ 2 * m₄)))
    (hΛK : ∀ K : ℕ, Λ K = 2 * (KP + ((k + 1 : ℕ) : ℝ) ^ 2 * ε) +
      ((∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 +
      |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1|) * ((|s| / 2) ^ 2 * ((K : ℝ) ^ 2 * m₄)))
    (hlam : ∀ K, 1 ≤ K → K ≤ k + 1 → 0 < lam K) (hr0 : ∀ K, 0 ≤ r K)
    (δs : ℝ) (hδs : 0 < δs)
    (hsmall : ∀ K, 1 ≤ K → K ≤ k + 1 → smallOK B T (lam K) v |s| |s| M₁ m₄ (r K) K)
    {M2 E C₁ C₂ a z cA : ℝ} (hE0 : 0 ≤ E) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hM2 : ∫ x, edgeρd ν d x ^ 2
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤ M2)
    (hX : ∀ K, 1 ≤ K → K ≤ k + 1 →
      relXBound ν d θ B c u₁ n v (lam K) (lamP - ((k + 1 : ℕ) : ℝ) ^ 2 * ε) (r K) |s| M₁ m₄ |s| K ≤
        E * C₁ ^ K)
    (hK : ∀ K, 1 ≤ K → K ≤ k + 1 → relKBound (lam K) (Λ K) v ≤ C₂)
    (ha : ∀ K, 1 ≤ K → K ≤ k + 1 → absBound c u₁ m₄ δs v (lam K) M2 K ≤ a) (ha0 : 0 ≤ a)
    (hz : 4 ≤ z) (hcA : 0 < cA) :
    exactRest ν d y s S k A' (liftErrC ν d y s) ≤
      2 * ((3 * E) * exp (((1 + C₁ * C₂) ^ (KP / σ0' ^ 2) - 1) * (-log η')) +
        a * ((p : ℝ) + 2) ^ (k + 1)) +
      (cA * ∫ x, (cubW ν x + highW ν d x) ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) +
        cA⁻¹ * (3 * ((k : ℝ) + 2) * (exp (((1 + z) ^ (KP / σ0' ^ 2) - 1) * (-log η')) *
          (4 / z) ^ (k + 1)))) / 2 +
      2 * (3 * (exp (((1 + z) ^ (KP / σ0' ^ 2) - 1) * (-log η')) / z ^ (k + 1))) := by
  set η := |∫ w, w ^ 3 ∂(ν : Measure ℝ)| * |s| * Real.sqrt M₁ +
    |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s ^ 2 * M₁ / 4) with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hv0 : (0 : ℝ) ≤ (v : ℝ) := NNReal.coe_nonneg v
  have hsq : ∀ K : ℕ, K ≤ 2 * (k + 1) → (K : ℝ) ^ 2 ≤ ((2 * (k + 1) : ℕ) : ℝ) ^ 2 := fun K hK =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hK) 2
  -- lift inputs
  have hpop : ∀ J, J ⊆ S → J.card ≤ k + 1 → ∀ x : Fin J.card → ℝ,
      lamP * (∑ i, (x i) ^ 2) ≤ bil (popBlock A'' J) x x ∧
        bil (popBlock A'' J) x x ≤ KP * (∑ i, (x i) ^ 2) :=
    fun J _ _ x => block_window A'' hlo hhi J x
  have hgramP : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      gramDiscrepancy (regCov (liftCov ν (liftA y (enumJ J)) (liftR y (enumJ J) s)) v)
        (popBlock A'' J) ≤ δ * lamP := fun J hJ hc' => by
    have h1 := lift_blocks_of_entry ν y s S A'' hM₁.le (v : ℝ) hv0 hM hD hcorr J hJ
    have h2 := hsq J.card (by omega)
    have h3 : 0 ≤ η + ε + (v : ℝ) := by positivity
    calc _ ≤ _ := h1
      _ ≤ ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * (η + ε + v) := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ δ * lamP := hdisc
  have hgram : ∀ J, J ⊆ S → J.card ≤ k + 1 → ∀ x : Fin J.card → ℝ,
      (lamP - ((k + 1 : ℕ) : ℝ) ^ 2 * ε) * ∑ l, x l ^ 2 ≤
          ∑ i, (∑ l, x l * colA y (enumJ J l) i) ^ 2 ∧
        ∑ i, (∑ l, x l * colA y (enumJ J l) i) ^ 2 ≤
          (KP + ((k + 1 : ℕ) : ℝ) ^ 2 * ε) * ∑ l, x l ^ 2 := fun J hJ hc' x => by
    have h := sparse_gram_of_entry y S A'' hlo hhi hcorr J hJ x
    have hc2 : (J.card : ℝ) ^ 2 * ε ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hc') 2) hε
    have hx0 : 0 ≤ ∑ l, x l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hx0) h.1
    · exact h.2.trans (mul_le_mul_of_nonneg_right (by linarith) hx0)
  have hJ := hJ_of_data_pop weights hB y s S k hd hθ hc hdamp v hv A'' hlP hKP hpop d0 d1 hgramP
    (fun K hK => hprice K (by omega)) hκ hD hM₁ hm₄ hM h4 hcg hgram lam Λ r hlamK hΛK hlam hr0
    δs hδs hsmall hE0 hC₁ hM2 hX hK ha ha0
  have hJ' : ∀ J, J ⊆ S → J.card ≤ k + 1 → |liftErrC ν d y s J| ≤
      (3 * E) * ((C₁ * C₂) ^ J.card *
        (stdPi (Fin (p + 1))).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}) + a :=
    fun J hJS hJk => by rw [liftErrC, abs_abs]; exact hJ J hJS hJk
  -- sieve inputs
  have hblock : ∀ U, U ⊆ S → k + 1 ≤ U.card → U.card ≤ 2 * (k + 1) →
      (∀ x, lamP * (∑ i, (x i) ^ 2) ≤ bil (popBlock A'' U) x x) ∧
      (∀ x, bil (popBlock A'' U) x x ≤ KP * (∑ i, (x i) ^ 2)) ∧
      gramDiscrepancy (popBlock A' U) (popBlock A'' U) ≤ δ * lamP := fun U hU _ hU2 => by
    obtain ⟨b1, b2, b3⟩ := sieve_blocks_of_entry ν y s S A' A'' hA' hM₁.le hlo hhi hM hD hcorr U hU
    refine ⟨b1, b2, b3.trans ?_⟩
    have h2 := hsq U.card hU2
    have h3 : 0 ≤ η + ε := by positivity
    calc _ ≤ ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * (η + ε) := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * (η + ε + v) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ δ * lamP := hdisc
  exact exactRest_le_pop ν d y s S k A' A'' (liftErrC ν d y s) hκ hA' hσ0' hdiag' hhi hKP
    (mul_nonneg hC₁ hC₂) ep' hδ' (by linarith) ha0 central' hJ' hz hcA hlP hKP d0 d1 hblock
    (fun K _ hK2 => hprice K hK2)

end Section811
end OrdinaryWildThreeHalves
