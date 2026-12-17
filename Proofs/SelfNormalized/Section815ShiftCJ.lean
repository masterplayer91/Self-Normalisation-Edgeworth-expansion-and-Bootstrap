/-
  The edge (cubic-correction) part of the inner shift: moved sieve against population cubic
  contractions, and the moved arrays against the reference arrays at `w = 1`.
-/
import SelfNormalized.Section815ShiftY
import SelfNormalized.Section814ILRQ

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

/-- Generic sieve linearization with a fixed family of contraction tensors. -/
theorem sieve_lin_gen (S : Finset (Fin p)) (k : ℕ) (s : ℝ) (κ' : Fin 4 → ℝ)
    (aJ bJ : (J : Finset (Fin p)) → Fin n → Fin J.card → ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (rem : Finset (Fin p) → ℝ)
    (h : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |edgeCorr (aJ J) (bJ J) κ' (fun _ => s) - cubLin (aJ J) (bJ J) κ' (D3 J)| ≤ rem J) :
    |corrSum S (fun J => edgeCorr (aJ J) (bJ J) κ' (fun _ => s)) k -
        corrSum S (fun J => cubLin (aJ J) (bJ J) κ' (D3 J)) k| ≤ decErr S rem k := by
  refine (corrSum_sub_le S _ _ k).trans ?_
  unfold decErr
  refine sum_le_sum fun i hi => sum_le_sum fun J hJ => ?_
  split_ifs with hJS
  · have hc : J.card ≤ k + 1 := by
      rw [mem_powersetCard] at hJ; rw [hJ.2]; rw [Finset.mem_range] at hi; omega
    exact h J hJS hc
  · exact le_rfl

theorem movedCJ_eq_gv (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n)
    (J : Finset (Fin p)) :
    movedCJ ν x s 0 β J = edgeCorr (gvA ν (movedA x (enumJ J) 0) (movedR x (enumJ J) s β))
      (gvB ν (movedR x (enumJ J) s β)) (edgeκ ν) (fun _ => s) := rfl

/-- The moved block arrays. -/
def mvA (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n) (J : Finset (Fin p)) :
    Fin n → Fin J.card → ℝ := gvA ν (movedA x (enumJ J) 0) (movedR x (enumJ J) s β)
def mvB (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n) (J : Finset (Fin p)) :
    Fin n → Fin J.card → ℝ := gvB ν (movedR x (enumJ J) s β)

/-- Per-block moved cubic remainder. -/
def mvRem (ν : ProbabilityMeasure ℝ) (Cb : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (x : Rows n p)
    (s : ℝ) (β : Vec n) (J : Finset (Fin p)) : ℝ :=
  Cb ^ J.card * cubMass (mvA ν x s β J) (mvB ν x s β J) (edgeκ ν) *
    blockDev A J (mvA ν x s β J) (mvB ν x s β J) * logW (blockG A J s) ^ 2 *
    Real.sqrt (logW (blockG A J s)) * blockG A J s

/-- **Moved sieve = population cubic contractions** (one tensor family for all arrays). -/
theorem moved_sieve_lin (ν : ProbabilityMeasure ℝ) {Cb c₀ : ℝ} (A : Matrix (Fin p) (Fin p) ℝ)
    (s : ℝ) (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ)
    (hcmp : ∀ J (a b : Fin n → Fin J.card → ℝ) (κ' : Fin 4 → ℝ),
      blockDev A J a b * logW (blockG A J s) ≤ c₀ →
      |edgeCorr a b κ' (fun _ => s) - cubLin a b κ' (D3 J)| ≤
        Cb ^ J.card * cubMass a b κ' * blockDev A J a b * logW (blockG A J s) ^ 2 *
          Real.sqrt (logW (blockG A J s)) * blockG A J s)
    (x : Rows n p) (β : Vec n) (S : Finset (Fin p)) (k : ℕ)
    (hsm : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      blockDev A J (mvA ν x s β J) (mvB ν x s β J) * logW (blockG A J s) ≤ c₀) :
    |corrSum S (movedCJ ν x s 0 β) k -
        corrSum S (fun J => cubLin (mvA ν x s β J) (mvB ν x s β J) (edgeκ ν) (D3 J)) k| ≤
      decErr S (mvRem ν Cb A x s β) k :=
  sieve_lin_gen S k s (edgeκ ν) (mvA ν x s β) (mvB ν x s β) D3 _
    fun J hJ hc => hcmp J _ _ _ (hsm J hJ hc)

theorem liftR_colA (x : Rows n p) (s : ℝ) (J : Finset (Fin p)) (l : Fin J.card) (i : Fin n) :
    liftR x (enumJ J) s l i = -s / 2 * colA x (enumJ J l) i ^ 2 := by
  rw [Section813.colA_sq_eq]; unfold liftR; field_simp

/-- Entries of the moved arrays against the reference arrays at `w = 1`. -/
theorem mvA_sub_ref (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n)
    (J : Finset (Fin p)) (i : Fin n) (l : Fin J.card) :
    mvA ν x s β J i l - refA ν x J s 1 i l = m3c ν * β i := by
  unfold mvA gvA refA movedA movedR m3c
  rw [Pi.add_apply, Pi.add_apply, liftR_colA]
  simp only [Pi.one_apply, Pi.zero_apply, one_mul, add_zero]
  show colA x (enumJ J l) i + _ - _ = _
  ring

theorem mvB_sub_ref (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n)
    (J : Finset (Fin p)) (i : Fin n) (l : Fin J.card) :
    mvB ν x s β J i l - refB ν x J s 1 i l = σc ν * β i := by
  unfold mvB gvB refB movedR σc
  rw [Pi.add_apply, liftR_colA]
  simp only [Pi.one_apply, one_mul]
  ring

/-- Row envelope of both array systems. -/
def mvM (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n) (J : Finset (Fin p))
    (i : Fin n) : ℝ :=
  (1 + (|m3c ν| + σc ν) * |s|) * ∑ j ∈ J, |colA x j i| + (|m3c ν| + σc ν) * |β i|

theorem colA_abs_le_one' (x : Rows n p) (j : Fin p) (i : Fin n) : |colA x j i| ≤ 1 :=
  Section813.colA_abs_le_one x j i

theorem enum_le_sum (x : Rows n p) (J : Finset (Fin p)) (l : Fin J.card) (i : Fin n) :
    |colA x (enumJ J l) i| ≤ ∑ j ∈ J, |colA x j i| :=
  Finset.single_le_sum (f := fun j => |colA x j i|) (fun _ _ => abs_nonneg _)
    (Finset.orderEmbOfFin_mem J rfl l)

theorem ref_entries_le (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n)
    (J : Finset (Fin p)) (i : Fin n) (l : Fin J.card) :
    |refA ν x J s 1 i l| ≤ mvM ν x s β J i ∧ |refB ν x J s 1 i l| ≤ mvM ν x s β J i := by
  have hc := colA_abs_le_one' x (enumJ J l) i
  have he := enum_le_sum x J l i
  have hσ : 0 ≤ σc ν := Real.sqrt_nonneg _
  set c := colA x (enumJ J l) i
  have hc2 : c ^ 2 ≤ |c| := by
    rw [← sq_abs]; nlinarith [abs_nonneg c]
  have hS : 0 ≤ ∑ j ∈ J, |colA x j i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0 ≤ (|m3c ν| + σc ν) * |β i| := by positivity
  unfold refA refB mvM
  simp only [Pi.one_apply, one_mul]
  constructor
  · calc |c + -(s * m3c ν) / 2 * c ^ 2| ≤ |c| + |m3c ν| * |s| * |c| := by
          refine (abs_add _ _).trans (add_le_add_left ?_ _)
          rw [abs_mul, abs_div, abs_neg, abs_mul, abs_two, abs_of_nonneg (sq_nonneg c)]
          have := mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ |s| * |m3c ν| / 2)
          have k : |s| * |m3c ν| / 2 * |c| = (|m3c ν| * |s| * |c|) / 2 := by ring
          have hp : 0 ≤ |m3c ν| * |s| * |c| := by positivity
          linarith
      _ ≤ (1 + (|m3c ν| + σc ν) * |s|) * ∑ j ∈ J, |colA x j i| := by
          have := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 + (|m3c ν| + σc ν) * |s|)
          have k : (1 + (|m3c ν| + σc ν) * |s|) * |c| = |c| + |m3c ν| * |s| * |c| + σc ν * |s| * |c| := by
            ring
          have hp : 0 ≤ |m3c ν| * |s| * |c| := by positivity
          have hq : 0 ≤ σc ν * |s| * |c| := by positivity
          have := abs_nonneg c
          linarith
      _ ≤ _ := le_add_of_nonneg_right hb
  · calc |-(σc ν * s) / 2 * c ^ 2| ≤ σc ν * |s| * |c| := by
          rw [abs_mul, abs_div, abs_neg, abs_mul, abs_two, abs_of_nonneg (sq_nonneg c), abs_of_nonneg hσ]
          have := mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ σc ν * |s| / 2)
          have k : σc ν * |s| / 2 * |c| = (σc ν * |s| * |c|) / 2 := by ring
          have hp : 0 ≤ σc ν * |s| * |c| := by positivity
          linarith
      _ ≤ (1 + (|m3c ν| + σc ν) * |s|) * ∑ j ∈ J, |colA x j i| := by
          have := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 + (|m3c ν| + σc ν) * |s|)
          have k : (1 + (|m3c ν| + σc ν) * |s|) * |c| = |c| + |m3c ν| * |s| * |c| + σc ν * |s| * |c| := by
            ring
          have hp : 0 ≤ |m3c ν| * |s| * |c| := by positivity
          have hq : 0 ≤ σc ν * |s| * |c| := by positivity
          have := abs_nonneg c
          linarith
      _ ≤ _ := le_add_of_nonneg_right hb

theorem mv_entries_le (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n)
    (J : Finset (Fin p)) (i : Fin n) (l : Fin J.card) :
    |mvA ν x s β J i l| ≤ mvM ν x s β J i ∧ |mvB ν x s β J i l| ≤ mvM ν x s β J i := by
  have hσ : 0 ≤ σc ν := Real.sqrt_nonneg _
  have hr := ref_entries_le ν x s 0 J i l
  have e0 : mvM ν x s 0 J i + (|m3c ν| + σc ν) * |β i| = mvM ν x s β J i := by
    unfold mvM; simp
  have ha : mvA ν x s β J i l = refA ν x J s 1 i l + m3c ν * β i := by
    rw [← mvA_sub_ref ν x s β J i l]; ring
  have hb : mvB ν x s β J i l = refB ν x J s 1 i l + σc ν * β i := by
    rw [← mvB_sub_ref ν x s β J i l]; ring
  rw [ha, hb, ← e0]
  constructor
  · refine (abs_add _ _).trans (add_le_add hr.1 ?_)
    rw [abs_mul]; nlinarith [abs_nonneg (β i), abs_nonneg (m3c ν)]
  · refine (abs_add _ _).trans (add_le_add hr.2 ?_)
    rw [abs_mul, abs_of_nonneg hσ]; nlinarith [abs_nonneg (β i), abs_nonneg (m3c ν)]

/-- **Moved contraction against the reference contraction at `w = 1`.** -/
theorem cubLin_mv_ref (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) :
    |cubLin (mvA ν x s β J) (mvB ν x s β J) (edgeκ ν) (D3 J) - refCub ν s x D3 1 J| ≤
      (∑ e : Fin 4, |edgeκ ν e|) * (∑ ι, |D3 J ι|) *
        ∑ i, 3 * ((|m3c ν| + σc ν) * |β i|) * mvM ν x s β J i ^ 2 := by
  have hσ : 0 ≤ σc ν := Real.sqrt_nonneg _
  unfold refCub
  refine cubLin_sub_le _ _ _ _ _ _ (mvM ν x s β J) (fun i => (|m3c ν| + σc ν) * |β i|)
    (fun i l => ⟨(mv_entries_le ν x s β J i l).1, (mv_entries_le ν x s β J i l).2,
      (ref_entries_le ν x s β J i l).1, (ref_entries_le ν x s β J i l).2⟩) fun i l => ⟨?_, ?_⟩
  · rw [mvA_sub_ref, abs_mul]; show _ ≤ (|m3c ν| + σc ν) * |β i|
    nlinarith [abs_nonneg (β i), abs_nonneg (m3c ν)]
  · rw [mvB_sub_ref, abs_mul, abs_of_nonneg hσ]; show _ ≤ (|m3c ν| + σc ν) * |β i|
    nlinarith [abs_nonneg (β i), abs_nonneg (m3c ν)]

theorem decErr_smul (S : Finset (Fin p)) (r : Finset (Fin p) → ℝ) (c : ℝ) (k : ℕ) :
    decErr S (fun J => c * r J) k = c * decErr S r k := by
  unfold decErr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs <;> simp

theorem decErr_nonneg' (S : Finset (Fin p)) (r : Finset (Fin p) → ℝ) (hr : ∀ J, 0 ≤ r J) (k : ℕ) :
    0 ≤ decErr S r k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exacts [hr _, le_rfl]

/-- Per-row version of `cubLin_sub_le`. -/
theorem cubRow_sub_le {k : ℕ} (a b a' b' : Fin n → Fin k → ℝ) (κ' : Fin 4 → ℝ)
    (D3 : (Fin 3 → Fin k) → ℝ) (i : Fin n) (M δ : ℝ)
    (hM : ∀ j, |a i j| ≤ M ∧ |b i j| ≤ M ∧ |a' i j| ≤ M ∧ |b' i j| ≤ M)
    (hδ : ∀ j, |a i j - a' i j| ≤ δ ∧ |b i j - b' i j| ≤ δ) :
    |cubRow a b κ' D3 i - cubRow a' b' κ' D3 i| ≤
      (∑ e : Fin 4, |κ' e|) * (∑ ι, |D3 ι|) * (3 * δ * M ^ 2) := by
  unfold cubRow
  rw [← sum_sub_distrib, sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ι _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine prod3_sub_le _ _ (fun q => ?_) (fun q => ?_) (fun q => ?_)
  · split_ifs
    · exact (hM (ι q)).1
    · exact (hM (ι q)).2.1
  · split_ifs
    · exact (hM (ι q)).2.2.1
    · exact (hM (ι q)).2.2.2
  · split_ifs
    · exact (hδ (ι q)).1
    · exact (hδ (ι q)).2

theorem cubRow_scale {k : ℕ} (c : Fin n → Fin k → ℝ) (κ' : Fin 4 → ℝ) (D3 : (Fin 3 → Fin k) → ℝ)
    (i : Fin n) (y : ℝ) :
    cubRow (fun i l => y * c i l) (fun _ _ => y * 0) κ' D3 i =
      y ^ 3 * cubRow c (fun _ _ => 0) κ' D3 i := by
  unfold cubRow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have : (∏ q : Fin 3, if (q : ℕ) < (e : ℕ) then y * c i (ι q) else y * 0) =
      y ^ 3 * ∏ q : Fin 3, if (q : ℕ) < (e : ℕ) then c i (ι q) else 0 := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    split_ifs <;> ring
  rw [this]; ring

/-- The cubic (linear-array) part of the reference row sieve. -/
def refRow0 (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ)
    (i : Fin n) : ℝ :=
  corrSum T (fun J => cubRow (fun i l => colA x (enumJ J l) i) (fun _ _ => 0) (edgeκ ν) (D3 J) i) k

/-- Per-block row weight of the non-cubic part. -/
def refRw (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (i : Fin n) (J : Finset (Fin p)) : ℝ :=
  (∑ e : Fin 4, |edgeκ ν e|) * (∑ ι, |D3 J ι|) *
    (3 * (|s * m3c ν| / 2 + |σc ν * s| / 2) * (∑ j ∈ J, colA x j i ^ 2) * (∑ j ∈ J, |colA x j i|) ^ 2)

theorem refRw_nonneg (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (i : Fin n) (J : Finset (Fin p)) :
    0 ≤ refRw ν s x D3 i J := by
  unfold refRw
  have : 0 ≤ ∑ j ∈ J, colA x j i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  positivity

/-- **Reference row sieve = cubic part + quartic-and-higher remainder.** -/
theorem refRow_sub_cubic (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ)
    (i : Fin n) (y : ℝ) :
    |refRow ν s x D3 T k i y - y ^ 3 * refRow0 ν x D3 T k i| ≤
      (2 * y ^ 4 + 2 * (|s * m3c ν| / 2 + |σc ν * s| / 2) ^ 2 * y ^ 6) *
        decErr T (refRw ν s x D3 i) k := by
  set K := |s * m3c ν| / 2 + |σc ν * s| / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have e0 : y ^ 3 * refRow0 ν x D3 T k i = corrSum T (fun J => cubRow
      (fun i l => y * colA x (enumJ J l) i) (fun _ _ => y * 0) (edgeκ ν) (D3 J) i) k := by
    unfold refRow0 corrSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs
    · exact (cubRow_scale (fun i l => colA x (enumJ J l) i) (edgeκ ν) (D3 J) i y).symm
    · simp
  rw [e0]
  unfold refRow
  refine (corrSum_sub_le T _ _ k).trans ?_
  rw [← decErr_smul]
  refine decErr_le_of T _ _ k fun J _ _ => ?_
  set Sa := ∑ j ∈ J, |colA x j i|
  set Sq := ∑ j ∈ J, colA x j i ^ 2
  have hSa : 0 ≤ Sa := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSq : 0 ≤ Sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : ∀ l : Fin J.card, |colA x (enumJ J l) i| ≤ Sa := fun l => enum_le_sum x J l i
  have hc2 : ∀ l : Fin J.card, colA x (enumJ J l) i ^ 2 ≤ Sq := fun l =>
    Finset.single_le_sum (f := fun j => colA x j i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.orderEmbOfFin_mem J rfl l)
  have hc1 : ∀ l : Fin J.card, colA x (enumJ J l) i ^ 2 ≤ |colA x (enumJ J l) i| := fun l => by
    have := colA_abs_le_one' x (enumJ J l) i
    rw [← sq_abs]; nlinarith [abs_nonneg (colA x (enumJ J l) i)]
  have hy := abs_nonneg y
  have key := cubRow_sub_le (refA ν x J s (fun _ => y)) (refB ν x J s (fun _ => y))
    (fun i l => y * colA x (enumJ J l) i) (fun _ _ => y * 0) (edgeκ ν) (D3 J) i
    ((|y| + K * y ^ 2) * Sa) (K * y ^ 2 * Sq) (fun l => ?_) (fun l => ?_)
  · refine key.trans (le_of_eq_of_le rfl ?_)
    unfold refRw
    have hM : ((|y| + K * y ^ 2) * Sa) ^ 2 ≤ (2 * y ^ 2 + 2 * K ^ 2 * y ^ 4) * Sa ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [sq_nonneg (|y| - K * y ^ 2), sq_abs y]
    have hA : 0 ≤ (∑ e : Fin 4, |edgeκ ν e|) * (∑ ι, |D3 J ι|) := by positivity
    have := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 3 * (K * y ^ 2 * Sq))
    calc (∑ e : Fin 4, |edgeκ ν e|) * (∑ ι, |D3 J ι|) * (3 * (K * y ^ 2 * Sq) * ((|y| + K * y ^ 2) * Sa) ^ 2)
        ≤ (∑ e : Fin 4, |edgeκ ν e|) * (∑ ι, |D3 J ι|) *
          (3 * (K * y ^ 2 * Sq) * ((2 * y ^ 2 + 2 * K ^ 2 * y ^ 4) * Sa ^ 2)) :=
          mul_le_mul_of_nonneg_left this hA
      _ = _ := by ring
  · have hz := hc l
    have hz2 := hc1 l
    set c := colA x (enumJ J l) i
    have hq : |-(s * m3c ν) / 2| ≤ K := by
      rw [abs_div, abs_neg, abs_two]; have := abs_nonneg (σc ν * s); linarith
    have hr : |-(σc ν * s) / 2| ≤ K := by
      rw [abs_div, abs_neg, abs_two]; have := abs_nonneg (s * m3c ν); linarith
    have hyc : |y * c| ≤ |y| * Sa := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz hy
    have hsq : |(y * c) ^ 2| ≤ y ^ 2 * Sa := by
      rw [abs_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_mul_of_nonneg_left (hz2.trans hz) (sq_nonneg y)
    have hq2 : |-(s * m3c ν) / 2 * (y * c) ^ 2| ≤ K * y ^ 2 * Sa := by
      rw [abs_mul, mul_assoc]; exact mul_le_mul hq hsq (abs_nonneg _) hK0
    have hr2 : |-(σc ν * s) / 2 * (y * c) ^ 2| ≤ K * y ^ 2 * Sa := by
      rw [abs_mul, mul_assoc]; exact mul_le_mul hr hsq (abs_nonneg _) hK0
    have hKS : 0 ≤ K * y ^ 2 * Sa := by positivity
    have hyS : 0 ≤ |y| * Sa := by positivity
    unfold refA refB
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (abs_add _ _).trans ?_
      have : (|y| + K * y ^ 2) * Sa = |y| * Sa + K * y ^ 2 * Sa := by ring
      linarith
    · have : (|y| + K * y ^ 2) * Sa = |y| * Sa + K * y ^ 2 * Sa := by ring
      linarith
    · have : (|y| + K * y ^ 2) * Sa = |y| * Sa + K * y ^ 2 * Sa := by ring
      show |y * c| ≤ _
      linarith
    · have : (|y| + K * y ^ 2) * Sa = |y| * Sa + K * y ^ 2 * Sa := by ring
      simp only [mul_zero, abs_zero]; linarith
  · have hz2 := hc2 l
    set c := colA x (enumJ J l) i
    have hq : |-(s * m3c ν) / 2| ≤ K := by
      rw [abs_div, abs_neg, abs_two]; have := abs_nonneg (σc ν * s); linarith
    have hr : |-(σc ν * s) / 2| ≤ K := by
      rw [abs_div, abs_neg, abs_two]; have := abs_nonneg (s * m3c ν); linarith
    have hsq : |(y * c) ^ 2| ≤ y ^ 2 * Sq := by
      rw [abs_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_mul_of_nonneg_left hz2 (sq_nonneg y)
    unfold refA refB
    constructor
    · show |y * c + -(s * m3c ν) / 2 * (y * c) ^ 2 - y * c| ≤ _
      rw [add_sub_cancel_left, abs_mul, mul_assoc]; exact mul_le_mul hq hsq (abs_nonneg _) hK0
    · show |-(σc ν * s) / 2 * (y * c) ^ 2 - y * 0| ≤ _
      rw [mul_zero, sub_zero, abs_mul, mul_assoc]; exact mul_le_mul hr hsq (abs_nonneg _) hK0

/-- **The reference sieve at `w = 1` against its weight mean** (skewness one). -/
theorem refCub_one_sub_mean (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ)
    (hm3 : ∫ y, y ^ 3 ∂(ν : Measure ℝ) = 1)
    (hi : ∀ i, Integrable (refRow ν s x D3 T k i) (ν : Measure ℝ))
    (h3 : Integrable (fun y : ℝ => y ^ 3) (ν : Measure ℝ))
    (h4 : Integrable (fun y : ℝ => y ^ 4) (ν : Measure ℝ))
    (h6 : Integrable (fun y : ℝ => y ^ 6) (ν : Measure ℝ)) :
    |corrSum T (refCub ν s x D3 1) k - ∑ i, ∫ y, refRow ν s x D3 T k i y ∂(ν : Measure ℝ)| ≤
      (2 + 2 * (|s * m3c ν| / 2 + |σc ν * s| / 2) ^ 2 + 2 * (∫ y, y ^ 4 ∂(ν : Measure ℝ)) +
        2 * (|s * m3c ν| / 2 + |σc ν * s| / 2) ^ 2 * (∫ y, y ^ 6 ∂(ν : Measure ℝ))) *
        ∑ i, decErr T (refRw ν s x D3 i) k := by
  set K := |s * m3c ν| / 2 + |σc ν * s| / 2
  rw [refCub_row, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  set R0 := refRow0 ν x D3 T k i
  set dE := decErr T (refRw ν s x D3 i) k
  have hdE : 0 ≤ dE := decErr_nonneg' T _ (refRw_nonneg ν s x D3 i) k
  have p1 : |refRow ν s x D3 T k i 1 - R0| ≤ (2 + 2 * K ^ 2) * dE := by
    have h := refRow_sub_cubic ν s x D3 T k i 1
    simp only [one_pow, one_mul, mul_one] at h
    exact h
  have hd : Integrable (fun y => refRow ν s x D3 T k i y - y ^ 3 * R0) (ν : Measure ℝ) :=
    (hi i).sub (h3.mul_const R0)
  have hdom : Integrable (fun y : ℝ => (2 * y ^ 4 + 2 * K ^ 2 * y ^ 6) * dE) (ν : Measure ℝ) :=
    (((h4.const_mul 2).add (h6.const_mul (2 * K ^ 2))).mul_const dE).congr
      (ae_of_all _ fun y => by simp only [Pi.add_apply])
  have p2 : |∫ y, (refRow ν s x D3 T k i y - y ^ 3 * R0) ∂(ν : Measure ℝ)| ≤
      (2 * (∫ y, y ^ 4 ∂(ν : Measure ℝ)) + 2 * K ^ 2 * (∫ y, y ^ 6 ∂(ν : Measure ℝ))) * dE := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono hd.abs hdom fun y => refRow_sub_cubic ν s x D3 T k i y).trans (le_of_eq ?_)
    rw [integral_mul_const, integral_add (h4.const_mul 2) (h6.const_mul _), integral_const_mul,
      integral_const_mul]
  have e : ∫ y, (refRow ν s x D3 T k i y - y ^ 3 * R0) ∂(ν : Measure ℝ) =
      ∫ y, refRow ν s x D3 T k i y ∂(ν : Measure ℝ) - R0 := by
    rw [integral_sub (hi i) (h3.mul_const R0), integral_mul_const, hm3, one_mul]
  rw [e] at p2
  have t := abs_sub (refRow ν s x D3 T k i 1 - R0) (∫ y, refRow ν s x D3 T k i y ∂(ν : Measure ℝ) - R0)
  rw [show refRow ν s x D3 T k i 1 - R0 - (∫ y, refRow ν s x D3 T k i y ∂(ν : Measure ℝ) - R0) =
    refRow ν s x D3 T k i 1 - ∫ y, refRow ν s x D3 T k i y ∂(ν : Measure ℝ) by ring] at t
  have : (2 + 2 * K ^ 2 + 2 * (∫ y, y ^ 4 ∂(ν : Measure ℝ)) + 2 * K ^ 2 * (∫ y, y ^ 6 ∂(ν : Measure ℝ))) * dE =
      (2 + 2 * K ^ 2) * dE + (2 * (∫ y, y ^ 4 ∂(ν : Measure ℝ)) + 2 * K ^ 2 *
        (∫ y, y ^ 6 ∂(ν : Measure ℝ))) * dE := by ring
  show |refRow ν s x D3 T k i 1 - _| ≤ _
  linarith

/-- Row weight of the moved-vs-reference contraction difference. -/
def mvRefW (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows n p) (β : Vec n)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) : ℝ :=
  (∑ e : Fin 4, |edgeκ ν e|) * (∑ ι, |D3 J ι|) *
    ∑ i, 3 * ((|m3c ν| + σc ν) * |β i|) * mvM ν x s β J i ^ 2

/-- **The edge part of the shift.** With `κE = Σᵢ ∫ refRow` over a superset `T` of the kept set,
skewness one and finite weight moments. -/
theorem shiftCJ_le (ν : ProbabilityMeasure ℝ) {Cb c₀ : ℝ} (A : Matrix (Fin p) (Fin p) ℝ)
    (s : ℝ) (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ)
    (hcmp : ∀ J (a b : Fin n → Fin J.card → ℝ) (κ' : Fin 4 → ℝ),
      blockDev A J a b * logW (blockG A J s) ≤ c₀ →
      |edgeCorr a b κ' (fun _ => s) - cubLin a b κ' (D3 J)| ≤
        Cb ^ J.card * cubMass a b κ' * blockDev A J a b * logW (blockG A J s) ^ 2 *
          Real.sqrt (logW (blockG A J s)) * blockG A J s)
    (x : Rows n p) (β : Vec n) (S T : Finset (Fin p)) (hST : S ⊆ T) (k : ℕ)
    (hsm : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      blockDev A J (mvA ν x s β J) (mvB ν x s β J) * logW (blockG A J s) ≤ c₀)
    (hm3 : ∫ y, y ^ 3 ∂(ν : Measure ℝ) = 1)
    (hi : ∀ i, Integrable (refRow ν s x D3 T k i) (ν : Measure ℝ))
    (h3 : Integrable (fun y : ℝ => y ^ 3) (ν : Measure ℝ))
    (h4 : Integrable (fun y : ℝ => y ^ 4) (ν : Measure ℝ))
    (h6 : Integrable (fun y : ℝ => y ^ 6) (ν : Measure ℝ)) :
    |corrSum S (movedCJ ν x s 0 β) k - ∑ i, ∫ y, refRow ν s x D3 T k i y ∂(ν : Measure ℝ)| ≤
      decErr S (mvRem ν Cb A x s β) k + decErr S (mvRefW ν s x β D3) k +
        delSieve S T (refCub ν s x D3 1) k +
        (2 + 2 * (|s * m3c ν| / 2 + |σc ν * s| / 2) ^ 2 + 2 * (∫ y, y ^ 4 ∂(ν : Measure ℝ)) +
          2 * (|s * m3c ν| / 2 + |σc ν * s| / 2) ^ 2 * (∫ y, y ^ 6 ∂(ν : Measure ℝ))) *
          ∑ i, decErr T (refRw ν s x D3 i) k := by
  have h1 := moved_sieve_lin ν A s D3 hcmp x β S k hsm
  have h2 : |corrSum S (fun J => cubLin (mvA ν x s β J) (mvB ν x s β J) (edgeκ ν) (D3 J)) k -
      corrSum S (refCub ν s x D3 1) k| ≤ decErr S (mvRefW ν s x β D3) k :=
    (corrSum_sub_le S _ _ k).trans (decErr_le_of S _ _ k fun J _ _ => cubLin_mv_ref ν x s β D3 J)
  have g3 := corrSum_super S T hST (refCub ν s x D3 1) k
  have g4 := refCub_one_sub_mean ν s x D3 T k hm3 hi h3 h4 h6
  set κE := ∑ i, ∫ y, refRow ν s x D3 T k i y ∂(ν : Measure ℝ)
  calc |corrSum S (movedCJ ν x s 0 β) k - κE|
      = |(corrSum S (movedCJ ν x s 0 β) k -
            corrSum S (fun J => cubLin (mvA ν x s β J) (mvB ν x s β J) (edgeκ ν) (D3 J)) k) +
          (corrSum S (fun J => cubLin (mvA ν x s β J) (mvB ν x s β J) (edgeκ ν) (D3 J)) k -
            corrSum S (refCub ν s x D3 1) k) +
          (corrSum S (refCub ν s x D3 1) k - corrSum T (refCub ν s x D3 1) k) +
          (corrSum T (refCub ν s x D3 1) k - κE)| := by ring_nf
    _ ≤ _ := by
      refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add
        ((abs_add _ _).trans (add_le_add h1 h2)) g3)) g4)

end Section811
end OrdinaryWildThreeHalves
