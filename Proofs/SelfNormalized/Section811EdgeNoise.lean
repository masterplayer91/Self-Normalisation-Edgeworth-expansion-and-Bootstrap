/-
  §8.11, the Edgeworth side of the noise removal.
  * `gauss_strip_v`: `N(0,v){|x - t| ≤ d} ≤ 2d/√(2πv)`;
  * `gaussVec_mgf`, `gaussVec_law`: each coordinate of the Gaussian-pair vector is `N(0, C_jj)`;
  * `gaussVec_strip`: `P(|Y^G_j - t| ≤ d) ≤ 2d/√(2π C_jj)`;
  * `he_sq_le`, `rowWeight_sq_integrable`, `edgeρ_memLp`: the Edgeworth weight is in `L²`.
-/
import SelfNormalized.Section811Noise

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem gauss_strip_v {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (gaussianReal 0 v).real {x | |x - t| ≤ d} ≤ 2 * d / Real.sqrt (2 * π * v) := by
  have eqs : {x : ℝ | |x - t| ≤ d} = Set.Icc (t - d) (t + d) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_Icc, abs_le]; constructor <;>
      rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [eqs, measureReal_def, gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg 0 v x))]
  have b : ∀ x, gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * π * v))⁻¹ := fun x => by
    simp only [gaussianPDFReal_def, sub_zero]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  refine (integral_mono (integrable_gaussianPDFReal 0 v).restrict
    (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)) b).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : t - d ≤ t + d), smul_eq_mul]
  ring

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

theorem gaussVec_mgf (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ} (A R : Fin k → Vec n)
    (j : Fin k) (z : ℂ) :
    ∫ x, Complex.exp (z * (gaussVec ν A R x j : ℂ))
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      Complex.exp ((liftCov ν A R j j : ℂ) * z ^ 2 / 2) := by
  classical
  set zv : Fin k → ℂ := fun l => if l = j then z else 0
  have hsum : ∀ x, z * (gaussVec ν A R x j : ℂ) = ∑ l, zv l * (gaussVec ν A R x l : ℂ) :=
    fun x => by simp [zv]
  simp_rw [hsum, gaussVec_exp]
  have hprod : ∫ x : Fin n → ℝ × ℝ, ∏ i, gRow ν (∑ l, zv l * A l i) (∑ l, zv l * R l i) (x i)
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∏ i, ∫ q, gRow ν (∑ l, zv l * A l i) (∑ l, zv l * R l i) q
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    let ms : ∀ _ : Fin n, MeasureSpace (ℝ × ℝ) :=
      fun _ => ⟨(gaussianReal 0 1).prod (gaussianReal 0 1)⟩
    exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => ℝ × ℝ)
      (fun i q => gRow ν (∑ l, zv l * A l i) (∑ l, zv l * R l i) q) ms
      (fun _ => inferInstanceAs (SigmaFinite ((gaussianReal 0 1).prod (gaussianReal 0 1))))
  rw [hprod]
  simp_rw [gRow_integral weights hB]
  rw [← Complex.exp_sum, ← Finset.sum_div, lift_quadratic weights hB A R zv]
  congr 1
  simp only [zv, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

theorem liftCov_diag_nonneg (weights : weightClass ν B) {k n : ℕ} (A R : Fin k → Vec n)
    (j : Fin k) : 0 ≤ liftCov ν A R j j := by
  classical
  have h := liftCov_psd weights A R (fun l => if l = j then 1 else 0)
  unfold qf at h
  simpa [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.mem_univ] using h

theorem gaussVec_law (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ} (A R : Fin k → Vec n)
    (j : Fin k) :
    (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun x => gaussVec ν A R x j) =
      gaussianReal 0 ⟨liftCov ν A R j j, liftCov_diag_nonneg weights A R j⟩ := by
  have hm : Measurable fun x : Fin n → ℝ × ℝ => gaussVec ν A R x j :=
    (measurable_pi_apply j).comp (gaussVec_measurable ν A R)
  have := Measure.ext_of_complexMGF_eq (μ := Measure.pi fun _ : Fin n =>
      (gaussianReal 0 1).prod (gaussianReal 0 1))
    (μ' := gaussianReal 0 ⟨liftCov ν A R j j, liftCov_diag_nonneg weights A R j⟩)
    hm.aemeasurable aemeasurable_id (funext fun z => ?_)
  · rw [this, Measure.map_id]
  · rw [complexMGF_id_gaussianReal]
    unfold complexMGF
    rw [gaussVec_mgf weights hB]
    congr 1; push_cast; ring

theorem gaussVec_strip (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ} (A R : Fin k → Vec n)
    (j : Fin k) (hC : 0 < liftCov ν A R j j) (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {x | |gaussVec ν A R x j - t| ≤ d} ≤
      2 * d / Real.sqrt (2 * π * liftCov ν A R j j) := by
  have hm : Measurable fun x : Fin n → ℝ × ℝ => gaussVec ν A R x j :=
    (measurable_pi_apply j).comp (gaussVec_measurable ν A R)
  have hs : MeasurableSet {y : ℝ | |y - t| ≤ d} :=
    measurableSet_le ((measurable_id.sub_const _).abs) measurable_const
  have e := map_measureReal_apply hm hs (μ := Measure.pi fun _ : Fin n =>
    (gaussianReal 0 1).prod (gaussianReal 0 1))
  rw [gaussVec_law weights hB] at e
  have hv : (⟨liftCov ν A R j j, liftCov_diag_nonneg weights A R j⟩ : ℝ≥0) ≠ 0 := by
    intro h; have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h; simp at this; linarith
  have := gauss_strip_v hv t hd
  rw [e] at this
  exact this

theorem he_sq_le (a : ℕ) (x : ℝ) : he a x ^ 2 ≤ 10 * (1 + x ^ 6) := by
  have h2 : x ^ 2 ≤ 1 + x ^ 6 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x, sq_nonneg (x ^ 3)]
  have h4 : x ^ 4 ≤ 1 + x ^ 6 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x, sq_nonneg (x ^ 3)]
  rcases a with _ | _ | _ | _ | a <;> simp only [he]
  · nlinarith [sq_nonneg (x ^ 3)]
  · nlinarith
  · nlinarith
  · nlinarith [sq_nonneg (x ^ 3), sq_nonneg x]
  · nlinarith [sq_nonneg (x ^ 3)]

theorem gauss_poly6_integrable :
    Integrable (fun x : ℝ => 1 + x ^ 6) (gaussianReal 0 1) := by
  refine (integrable_const 1).add ?_
  have := (gauss_pow_exp_integrable 6 0).norm
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [zero_mul, Complex.exp_zero, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]

theorem rowWeight_sq_integrable (κ : Fin 4 → ℝ) :
    Integrable (fun q : ℝ × ℝ => rowWeight κ q ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hb : Integrable (fun q : ℝ × ℝ => (4 * ∑ a, κ a ^ 2 * 100) *
      ((1 + q.1 ^ 6) * (1 + q.2 ^ 6))) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (gauss_poly6_integrable.mul_prod gauss_poly6_integrable).const_mul _
  refine hb.mono' ((rowWeight_measurable κ).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold rowWeight
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun a : Fin 4 => κ a * (he a q.1 * he (3 - a) q.2))).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  push_cast
  have eR : (4 * ∑ a, κ a ^ 2 * 100) * ((1 + q.1 ^ 6) * (1 + q.2 ^ 6)) =
      ∑ a : Fin 4, 4 * (κ a ^ 2 * 100) * ((1 + q.1 ^ 6) * (1 + q.2 ^ 6)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [eR, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := he_sq_le a q.1
  have h2 := he_sq_le (3 - a) q.2
  have p1 : 0 ≤ 1 + q.1 ^ 6 := by positivity
  have p2 : 0 ≤ 1 + q.2 ^ 6 := by positivity
  have : he a q.1 ^ 2 * he (3 - a) q.2 ^ 2 ≤ (10 * (1 + q.1 ^ 6)) * (10 * (1 + q.2 ^ 6)) :=
    mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have hk := sq_nonneg (κ a)
  calc 4 * (κ a * (he a q.1 * he (3 - a) q.2)) ^ 2
      = 4 * κ a ^ 2 * (he a q.1 ^ 2 * he (3 - a) q.2 ^ 2) := by ring
    _ ≤ 4 * κ a ^ 2 * ((10 * (1 + q.1 ^ 6)) * (10 * (1 + q.2 ^ 6))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 4 * (κ a ^ 2 * 100) * ((1 + q.1 ^ 6) * (1 + q.2 ^ 6)) := by ring

theorem edgeρ_sq_integrable {n : ℕ} :
    Integrable (fun x => edgeρ ν x ^ 2)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  classical
  let ms : MeasureSpace (ℝ × ℝ) := ⟨(gaussianReal 0 1).prod (gaussianReal 0 1)⟩
  haveI : IsProbabilityMeasure (volume : Measure (ℝ × ℝ)) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  have hvol : (volume : Measure (Fin n → ℝ × ℝ)) =
      Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1) := rfl
  set F : Fin n → Fin n → ℝ × ℝ → ℝ := fun i l q =>
    if l = i then rowWeight (edgeκ ν) q ^ 2 else 1
  have iF : ∀ i l, Integrable (F i l) volume := fun i l => by
    simp only [F]; split_ifs
    · exact rowWeight_sq_integrable _
    · exact integrable_const _
  have hq : ∀ i, Integrable (fun x : Fin n → ℝ × ℝ => rowWeight (edgeκ ν) (x i) ^ 2) volume :=
    fun i => (Integrable.fintype_prod (iF i)).congr (ae_of_all _ fun x => by
      simp only [F]
      rw [Finset.prod_eq_single i (fun l _ hl => if_neg hl) (fun h => absurd (Finset.mem_univ i) h),
        if_pos rfl])
  have hbound : Integrable (fun x : Fin n → ℝ × ℝ =>
      2 + 2 * (n * ∑ i, rowWeight (edgeκ ν) (x i) ^ 2)) volume :=
    (integrable_const _).add ((integrable_finset_sum _ fun i _ => hq i).const_mul _ |>.const_mul _)
  rw [← hvol]
  refine hbound.mono' ((edgeρ_measurable ν).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold edgeρ
  have cs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i => rowWeight (edgeκ ν) (x i))
  rw [Finset.card_univ, Fintype.card_fin] at cs
  nlinarith [sq_nonneg (1 - ∑ i, rowWeight (edgeκ ν) (x i))]

theorem edgeρ_memLp {n : ℕ} :
    MemLp (edgeρ ν) 2
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (memLp_two_iff_integrable_sq (edgeρ_measurable ν).aestronglyMeasurable).mpr edgeρ_sq_integrable

end Section811
end OrdinaryWildThreeHalves
