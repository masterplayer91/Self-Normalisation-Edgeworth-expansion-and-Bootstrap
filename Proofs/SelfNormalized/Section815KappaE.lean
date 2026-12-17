/-
  Fluctuation of the edge centre `κE = Σᵢ ∫ refRow` at the parent, in the `AvgW` format.
-/
import SelfNormalized.Section815ShiftAll

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

variable {n p : ℕ}

namespace AvgW

/-- `AvgW` version of a sieve error sum. -/
def decW (S : Finset (Fin p)) (W : Finset (Fin p) → AvgW p) (k : ℕ) : AvgW p :=
  fsum (range (k + 2)) fun i => fsum ((univ : Finset (Fin p)).powersetCard i) fun J =>
    if J ⊆ S then W J else zero

theorem decW_nonneg (S : Finset (Fin p)) {W : Finset (Fin p) → AvgW p} (hW : ∀ J, (W J).Nonneg)
    (k : ℕ) : (decW S W k).Nonneg :=
  fsum_nonneg _ fun _ _ => fsum_nonneg _ fun J _ => by
    split_ifs
    · exact hW J
    · exact ⟨fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩

theorem eval_decW {N : ℕ} (S : Finset (Fin p)) (W : Finset (Fin p) → AvgW p) (k : ℕ) (c3 R)
    (x : Rows N p) :
    (decW S W k).eval c3 R x = Section811.decErr S (fun J => (W J).eval c3 R x) k := by
  classical
  unfold decW Section811.decErr
  rw [eval_fsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_fsum]
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs
  · rfl
  · exact eval_zero c3 R x

end AvgW

/-- Population version of the cubic contraction of a block. -/
def cubPop (ν : ProbabilityMeasure ℝ) (c3 : Fin p → Fin p → Fin p → ℝ) (n : ℕ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) : ℝ :=
  Section811.edgeκ ν 3 * ∑ ι, D3 J ι *
    (c3 (Section811.enumJ J (ι 0)) (Section811.enumJ J (ι 1)) (Section811.enumJ J (ι 2)) / sqrt n)

/-- Sample version. -/
def cubSam (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) : ℝ :=
  Section811.edgeκ ν 3 * ∑ ι, D3 J ι *
    AvgW.T3 x (Section811.enumJ J (ι 0)) (Section811.enumJ J (ι 1)) (Section811.enumJ J (ι 2))

theorem cubRow_lin_eq (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) :
    ∑ i, Section811.cubRow (fun i l => Section811.colA x (Section811.enumJ J l) i) (fun _ _ => 0)
      (Section811.edgeκ ν) (D3 J) i = cubSam ν x D3 J := by
  unfold Section811.cubRow cubSam AvgW.T3
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_four]
  have hz : ∀ e : Fin 4, (e : ℕ) < 3 → ∀ i, (∑ ι : Fin 3 → Fin J.card,
      (∏ q : Fin 3, if (q : ℕ) < (e : ℕ) then Section811.colA x (Section811.enumJ J (ι q)) i else 0) *
        D3 J ι) = 0 := fun e he i => Finset.sum_eq_zero fun ι _ => by
    rw [Finset.prod_eq_zero (i := ⟨2, by norm_num⟩) (Finset.mem_univ _)]
    · simp
    · simp only [Fin.val_mk]; rw [if_neg (by omega)]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun i _ => by rw [hz 0 (by decide) i, mul_zero],
    Finset.sum_eq_zero fun i _ => by rw [hz 1 (by decide) i, mul_zero],
    Finset.sum_eq_zero fun i _ => by rw [hz 2 (by decide) i, mul_zero]]
  simp only [zero_add]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.prod_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  rw [if_pos (by decide), if_pos (by decide), if_pos (by decide)]; ring

theorem refRow0_sum (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ) :
    ∑ i, Section811.refRow0 ν x D3 T k i = Section811.corrSum T (cubSam ν x D3) k := by
  unfold Section811.refRow0
  rw [← Section811.corrSum_sum]
  unfold Section811.corrSum
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs
  · exact cubRow_lin_eq ν x D3 J
  · rfl

theorem refRow_mean_sub (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ)
    (hm3 : ∫ y, y ^ 3 ∂(ν : Measure ℝ) = 1) (i : Fin n)
    (hi : Integrable (Section811.refRow ν s x D3 T k i) (ν : Measure ℝ))
    (h3 : Integrable (fun y : ℝ => y ^ 3) (ν : Measure ℝ))
    (h4 : Integrable (fun y : ℝ => y ^ 4) (ν : Measure ℝ))
    (h6 : Integrable (fun y : ℝ => y ^ 6) (ν : Measure ℝ)) :
    |∫ y, Section811.refRow ν s x D3 T k i y ∂(ν : Measure ℝ) - Section811.refRow0 ν x D3 T k i| ≤
      (2 * (∫ y, y ^ 4 ∂(ν : Measure ℝ)) + 2 * (|s * Section811.m3c ν| / 2 +
        |Section811.σc ν * s| / 2) ^ 2 * (∫ y, y ^ 6 ∂(ν : Measure ℝ))) *
        Section811.decErr T (Section811.refRw ν s x D3 i) k := by
  set K := |s * Section811.m3c ν| / 2 + |Section811.σc ν * s| / 2
  set R0 := Section811.refRow0 ν x D3 T k i
  set dE := Section811.decErr T (Section811.refRw ν s x D3 i) k
  have hd : Integrable (fun y => Section811.refRow ν s x D3 T k i y - y ^ 3 * R0) (ν : Measure ℝ) :=
    hi.sub (h3.mul_const R0)
  have hdom : Integrable (fun y : ℝ => (2 * y ^ 4 + 2 * K ^ 2 * y ^ 6) * dE) (ν : Measure ℝ) :=
    (((h4.const_mul 2).add (h6.const_mul (2 * K ^ 2))).mul_const dE).congr
      (ae_of_all _ fun y => by simp only [Pi.add_apply])
  have e : ∫ y, (Section811.refRow ν s x D3 T k i y - y ^ 3 * R0) ∂(ν : Measure ℝ) =
      ∫ y, Section811.refRow ν s x D3 T k i y ∂(ν : Measure ℝ) - R0 := by
    rw [integral_sub hi (h3.mul_const R0), integral_mul_const, hm3, one_mul]
  rw [← e]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono hd.abs hdom fun y => Section811.refRow_sub_cubic ν s x D3 T k i y).trans
    (le_of_eq ?_)
  rw [integral_mul_const, integral_add (h4.const_mul 2) (h6.const_mul _), integral_const_mul,
    integral_const_mul]

/-- Population edge centre. -/
def kappaEpop (ν : ProbabilityMeasure ℝ) (c3 : Fin p → Fin p → Fin p → ℝ) (n : ℕ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ) : ℝ :=
  Section811.corrSum T (cubPop ν c3 n D3) k

/-- Its weights. -/
def kappaEW (ν : ProbabilityMeasure ℝ) (Tm : ℝ) (n : ℕ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ) : AvgW p :=
  AvgW.decW T (fun J => AvgW.fsum univ fun ι : Fin 3 → Fin J.card =>
    (AvgW.triW (Section811.enumJ J (ι 0)) (Section811.enumJ J (ι 1)) (Section811.enumJ J (ι 2)) Tm n).smul
      (|Section811.edgeκ ν 3| * |D3 J ι|)) k

theorem kappaEW_nonneg (ν : ProbabilityMeasure ℝ) {Tm : ℝ} (hTm : 0 ≤ Tm) (n : ℕ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ) :
    (kappaEW ν Tm n D3 T k).Nonneg :=
  AvgW.decW_nonneg T (fun _ => AvgW.fsum_nonneg _ fun _ _ =>
    AvgW.smul_nonneg' (AvgW.triW_nonneg _ _ _ hTm n) (by positivity)) k

/-- **Fluctuation of the edge centre.** -/
theorem kappaE_fluct (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (k : ℕ)
    (R : Fin p → Fin p → ℝ) (c3 : Fin p → Fin p → Fin p → ℝ) {Tm : ℝ}
    (hm3 : ∫ y, y ^ 3 ∂(ν : Measure ℝ) = 1)
    (hi : ∀ i, Integrable (Section811.refRow ν s x D3 T k i) (ν : Measure ℝ))
    (h3 : Integrable (fun y : ℝ => y ^ 3) (ν : Measure ℝ))
    (h4 : Integrable (fun y : ℝ => y ^ 4) (ν : Measure ℝ))
    (h6 : Integrable (fun y : ℝ => y ^ 6) (ν : Measure ℝ))
    (htri : ∀ a b c : Fin p, |AvgW.T3 x a b c - c3 a b c / sqrt n| ≤
      (AvgW.triW a b c Tm n).eval c3 R x) :
    |(∑ i, ∫ y, Section811.refRow ν s x D3 T k i y ∂(ν : Measure ℝ)) - kappaEpop ν c3 n D3 T k| ≤
      (kappaEW ν Tm n D3 T k).eval c3 R x +
      (2 * (∫ y, y ^ 4 ∂(ν : Measure ℝ)) + 2 * (|s * Section811.m3c ν| / 2 +
        |Section811.σc ν * s| / 2) ^ 2 * (∫ y, y ^ 6 ∂(ν : Measure ℝ))) *
        ∑ i, Section811.decErr T (Section811.refRw ν s x D3 i) k := by
  have hA : |(∑ i, ∫ y, Section811.refRow ν s x D3 T k i y ∂(ν : Measure ℝ)) -
      Section811.corrSum T (cubSam ν x D3) k| ≤
      (2 * (∫ y, y ^ 4 ∂(ν : Measure ℝ)) + 2 * (|s * Section811.m3c ν| / 2 +
        |Section811.σc ν * s| / 2) ^ 2 * (∫ y, y ^ 6 ∂(ν : Measure ℝ))) *
        ∑ i, Section811.decErr T (Section811.refRw ν s x D3 i) k := by
    rw [← refRow0_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      refRow_mean_sub ν s x D3 T k hm3 i (hi i) h3 h4 h6)
  have hB : |Section811.corrSum T (cubSam ν x D3) k - kappaEpop ν c3 n D3 T k| ≤
      (kappaEW ν Tm n D3 T k).eval c3 R x := by
    unfold kappaEpop kappaEW
    rw [AvgW.eval_decW]
    refine (Section811.corrSum_sub_le T _ _ k).trans (Section811.decErr_le_of T _ _ k fun J _ _ => ?_)
    rw [AvgW.eval_fsum]
    unfold cubSam cubPop
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ι _ => ?_
    rw [AvgW.eval_smul, ← mul_sub, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (htri _ _ _) (by positivity)
  have t := abs_add ((∑ i, ∫ y, Section811.refRow ν s x D3 T k i y ∂(ν : Measure ℝ)) -
      Section811.corrSum T (cubSam ν x D3) k)
    (Section811.corrSum T (cubSam ν x D3) k - kappaEpop ν c3 n D3 T k)
  rw [sub_add_sub_cancel] at t
  linarith

end Section813
end OrdinaryWildThreeHalves
