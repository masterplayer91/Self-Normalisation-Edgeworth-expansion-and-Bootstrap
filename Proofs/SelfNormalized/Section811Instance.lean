/-
  §8.11, instantiating the smoothed orthant comparison for the lifted vector and the Edgeworth
  comparison measure.
  * `liftVec`: `Y_j(w) = Σᵢ (A_ji wᵢ + R_ji (wᵢ² - 1))`; `liftVec_exp_integrable` (bounded a.e.);
  * `gaussVec`: `Y^G_j(x) = Σᵢ (A_ji Gᵢ + R_ji Hᵢ)`, `Hᵢ = μ₃Gᵢ + τZᵢ`; `edgeρ = 1 + Σᵢ qᵢ`;
  * `gaussVec_transform`: `∫ edgeρ e^{Σ zⱼ Y^G_j} = (Πᵢ e^{E Uᵢ²/2})(1 + Σᵢ E Uᵢ³/6)`;
  * `edge_exp_integrable`: the exponential moment condition for the Edgeworth measure.
-/
import SelfNormalized.Section811Orthant

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

def liftVec {k n : ℕ} (A R : Fin k → Vec n) (w : Vec n) : Fin k → ℝ :=
  fun j => liftSum (A j) (R j) w

theorem liftVec_measurable {k n : ℕ} (A R : Fin k → Vec n) : Measurable (liftVec A R) :=
  measurable_pi_lambda _ fun j => liftSum_measurable (A j) (R j)

theorem abs_liftSum_le {n : ℕ} (a r : Vec n) (w : Vec n) (hw : ∀ i, |w i| ≤ B) :
    |liftSum a r w| ≤ ∑ i, (|a i| * B + |r i| * (B ^ 2 + 1)) := by
  unfold liftSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h2 : |w i ^ 2 - 1| ≤ B ^ 2 + 1 := by
    have : w i ^ 2 ≤ B ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (w i)) (hw i) 2; rwa [sq_abs] at this
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w i)]
  calc |a i * w i + r i * (w i ^ 2 - 1)| ≤ |a i * w i| + |r i * (w i ^ 2 - 1)| := abs_add _ _
    _ = |a i| * |w i| + |r i| * |w i ^ 2 - 1| := by rw [abs_mul, abs_mul]
    _ ≤ _ := by gcongr; exact hw i

theorem liftVec_exp_integrable (weights : weightClass ν B) {k n : ℕ} (A R : Fin k → Vec n)
    (a : Fin k → ℝ) :
    Integrable (fun w => |(1 : ℝ)| * ∏ j, Real.exp (a j * liftVec A R w j)) (sample ν n) := by
  have hall : ∀ᵐ w ∂sample ν n, ∀ i, |w i| ≤ B := by
    rw [ae_all_iff]; intro i; exact coord_ae (P := fun y => |y| ≤ B) (weight_support weights) i
  refine coord_bdd_integrable (C := ∏ j, Real.exp (|a j| *
    ∑ i, (|A j i| * B + |R j i| * (B ^ 2 + 1)))) ?_ (hall.mono fun w hw => ?_)
  · have := liftVec_measurable A R
    refine measurable_const.mul (Finset.measurable_prod _ fun j _ => ?_)
    exact (measurable_const.mul ((measurable_pi_apply j).comp this)).exp
  · rw [abs_one, one_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)]
    refine Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
    apply Real.exp_le_exp.mpr
    calc a j * liftVec A R w j ≤ |a j * liftVec A R w j| := le_abs_self _
      _ = |a j| * |liftVec A R w j| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_liftSum_le _ _ w hw) (abs_nonneg _)

/-- The Gaussian-side lifted vector. -/
def gaussVec (ν : ProbabilityMeasure ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (x : Fin n → ℝ × ℝ) : Fin k → ℝ :=
  fun j => ∑ i, (A j i * (x i).1 + R j i * ((∫ w, w ^ 3 ∂(ν : Measure ℝ)) * (x i).1 +
    Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * (x i).2))

def edgeρ (ν : ProbabilityMeasure ℝ) {n : ℕ} (x : Fin n → ℝ × ℝ) : ℝ :=
  1 + ∑ i, rowWeight (edgeκ ν) (x i)

theorem gaussVec_measurable (ν : ProbabilityMeasure ℝ) {k n : ℕ} (A R : Fin k → Vec n) :
    Measurable (gaussVec ν A R) := by
  refine measurable_pi_lambda _ fun j => ?_
  unfold gaussVec
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable fun x : Fin n → ℝ × ℝ => (x i).1 :=
    measurable_fst.comp (measurable_pi_apply i)
  have h2 : Measurable fun x : Fin n → ℝ × ℝ => (x i).2 :=
    measurable_snd.comp (measurable_pi_apply i)
  fun_prop

theorem rowWeight_measurable (κ : Fin 4 → ℝ) : Measurable (rowWeight κ) := by
  unfold rowWeight
  refine Finset.measurable_sum _ fun a _ => ?_
  exact measurable_const.mul (((he_measurable _).comp measurable_fst).mul
    ((he_measurable _).comp measurable_snd))

theorem edgeρ_measurable (ν : ProbabilityMeasure ℝ) {n : ℕ} : Measurable (edgeρ (n := n) ν) := by
  unfold edgeρ
  exact measurable_const.add (Finset.measurable_sum _ fun i _ =>
    (rowWeight_measurable _).comp (measurable_pi_apply i))

theorem gaussVec_exp {k n : ℕ} (A R : Fin k → Vec n) (z : Fin k → ℂ) (x : Fin n → ℝ × ℝ) :
    Complex.exp (∑ j, z j * (gaussVec ν A R x j : ℂ)) =
      ∏ i, gRow ν (∑ j, z j * A j i) (∑ j, z j * R j i) (x i) := by
  unfold gRow gaussVec
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Transform of the Edgeworth comparison measure in lifted coordinates.** -/
theorem gaussVec_transform (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ}
    (A R : Fin k → Vec n) (z : Fin k → ℂ) :
    ∫ x, (edgeρ ν x : ℂ) * Complex.exp (∑ j, z j * (gaussVec ν A R x j : ℂ))
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (∏ i, Complex.exp ((∫ w, liftRow B (∑ j, z j * A j i) (∑ j, z j * R j i) w ^ 2
        ∂(ν : Measure ℝ)) / 2)) *
        (1 + ∑ i, (∫ w, liftRow B (∑ j, z j * A j i) (∑ j, z j * R j i) w ^ 3
          ∂(ν : Measure ℝ)) / 6) := by
  simp_rw [gaussVec_exp]
  exact edgeworth_vector weights hB _ _

theorem he_abs_exp_integrable (k : ℕ) (p : ℝ) :
    Integrable (fun x : ℝ => |he k x| * Real.exp (p * x)) (gaussianReal 0 1) := by
  refine (he_exp_integrable k (p : ℂ)).norm.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul, Complex.norm_exp_ofReal]

theorem pair_exp_integrable (p c : ℝ) :
    Integrable (fun q : ℝ × ℝ => Real.exp (p * q.1 + c * q.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  refine ((gauss_exp_integrable p).mul_prod (gauss_exp_integrable c)).congr
    (ae_of_all _ fun q => ?_)
  simp only; rw [Real.exp_add]

theorem rowWeight_abs_exp_integrable (κ : Fin 4 → ℝ) (p c : ℝ) :
    Integrable (fun q : ℝ × ℝ => |rowWeight κ q| * Real.exp (p * q.1 + c * q.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hb : Integrable (fun q : ℝ × ℝ => ∑ a : Fin 4, |κ a| *
      ((|he a q.1| * Real.exp (p * q.1)) * (|he (3 - a) q.2| * Real.exp (c * q.2))))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_finset_sum _ fun a _ =>
      ((he_abs_exp_integrable a p).mul_prod (he_abs_exp_integrable (3 - a) c)).const_mul _
  refine hb.mono' ?_ (ae_of_all _ fun q => ?_)
  · exact (((rowWeight_measurable κ).abs).mul (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    unfold rowWeight
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [abs_mul, abs_mul, Real.exp_add]; ring

theorem edge_exp_integrable {k n : ℕ} (A R : Fin k → Vec n) (a : Fin k → ℝ) :
    Integrable (fun x => |edgeρ ν x| * ∏ j, Real.exp (a j * gaussVec ν A R x j))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  classical
  let ms : MeasureSpace (ℝ × ℝ) := ⟨(gaussianReal 0 1).prod (gaussianReal 0 1)⟩
  have sf : SigmaFinite (volume : Measure (ℝ × ℝ)) :=
    inferInstanceAs (SigmaFinite ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  set μ₃ := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  set τ := Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - μ₃ ^ 2)
  set p : Fin n → ℝ := fun i => ∑ j, a j * A j i + μ₃ * ∑ j, a j * R j i
  set c : Fin n → ℝ := fun i => τ * ∑ j, a j * R j i
  set e : Fin n → ℝ × ℝ → ℝ := fun i q => Real.exp (p i * q.1 + c i * q.2)
  have hprod : ∀ x : Fin n → ℝ × ℝ, ∏ j, Real.exp (a j * gaussVec ν A R x j) = ∏ i, e i (x i) :=
    fun x => by
    rw [← Real.exp_sum, ← Real.exp_sum]
    congr 1
    simp only [gaussVec, e, p, c, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  set F : Fin n → Fin n → ℝ × ℝ → ℝ := fun i l q =>
    if l = i then |rowWeight (edgeκ ν) q| * e l q else e l q
  have iE : ∀ l, Integrable (e l) volume := fun l => pair_exp_integrable (p l) (c l)
  have iF : ∀ i l, Integrable (F i l) volume := fun i l => by
    simp only [F]; split_ifs
    · exact rowWeight_abs_exp_integrable _ _ _
    · exact iE l
  have hbound : Integrable (fun x : Fin n → ℝ × ℝ => ∏ l, e l (x l) + ∑ i, ∏ l, F i l (x l))
      volume :=
    (Integrable.fintype_prod iE).add (integrable_finset_sum _ fun i _ => Integrable.fintype_prod (iF i))
  have hvol : (volume : Measure (Fin n → ℝ × ℝ)) =
      Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1) := rfl
  rw [← hvol]
  refine hbound.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((edgeρ_measurable ν).abs.mul (Finset.measurable_prod _ fun j _ =>
      (measurable_const.mul ((measurable_pi_apply j).comp (gaussVec_measurable ν A R))).exp))
      |>.aestronglyMeasurable
  · rw [hprod, Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_nonneg (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
    have hF : ∀ i, ∏ l, F i l (x l) = |rowWeight (edgeκ ν) (x i)| * ∏ l, e l (x l) := by
      intro i
      have : ∀ l, F i l (x l) = (if l = i then |rowWeight (edgeκ ν) (x l)| else 1) * e l (x l) :=
        fun l => by simp only [F]; split_ifs <;> ring
      simp_rw [this]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
    simp_rw [hF]
    rw [← Finset.sum_mul]
    have h0 : 0 ≤ ∏ l, e l (x l) := Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    have : |edgeρ ν x| ≤ 1 + ∑ i, |rowWeight (edgeκ ν) (x i)| := by
      unfold edgeρ
      refine (abs_add _ _).trans ?_
      rw [abs_one]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
    nlinarith

end Section811
end OrdinaryWildThreeHalves
