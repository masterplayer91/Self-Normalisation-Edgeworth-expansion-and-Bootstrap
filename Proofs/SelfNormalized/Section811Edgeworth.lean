/-
  §8.11, the Edgeworth comparison measure for one lift row.
  With `V = W² - 1 - μ₃W` (uncorrelated with `W`, `E V² = τ² = μ₄ - 1 - μ₃²`) the lift row is
  `U = pW + rV`, `p = s + rμ₃`. On the Gaussian side `(G, Z)` iid `N(0,1)` and
  `H = μ₃G + τZ`, so `sG + rH = pG + (rτ)Z`.
  * `he_exp_moment`, `he_pair`: `E[He_a(G) He_b(Z) e^{pG + cZ}] = p^a c^b e^{(p² + c²)/2}`;
  * `rowWeight_transform`: for `q = Σ_a κ_a He_a(G) He_{3-a}(Z)`,
    `E[q e^{pG + cZ}] = e^{(p²+c²)/2} Σ_a κ_a p^a c^{3-a}`;
  * `lift_third_moment`: `E U³ = Σ_a C(3,a) p^a r^{3-a} m_{a,3-a}`, `m_{ab} = E[W^a V^b]`;
  * `row_edgeworth`: with `κ_a = C(3,a) m_{a,3-a} / (6 τ^{3-a})`,
    `E[(1 + q) e^{sG + rH}] = e^{E U²/2} (1 + E U³/6)`:
    the target of `lifted_W6` is the transform of an explicit signed Gaussian measure.
-/
import SelfNormalized.Section811GaussMoments

open MeasureTheory Real Finset Complex ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- Probabilists' Hermite polynomials up to degree 3. -/
def he : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun x => x
  | 2 => fun x => x ^ 2 - 1
  | 3 => fun x => x ^ 3 - 3 * x
  | _ => fun _ => 0

theorem he_measurable (k : ℕ) : Measurable (he k) := by
  rcases k with _ | _ | _ | _ | k <;> simp only [he] <;> fun_prop

theorem he_exp_moment (k : ℕ) (hk : k ≤ 3) (z : ℂ) :
    ∫ x, (he k x : ℂ) * Complex.exp (z * x) ∂(gaussianReal 0 1) = z ^ k * Complex.exp (z ^ 2 / 2) := by
  interval_cases k
  · have := gauss_exp_moment 0 (by norm_num) z; simpa [he, gaussP] using this
  · have := gauss_exp_moment 1 (by norm_num) z; simpa [he, gaussP] using this
  · simpa [he] using (hermite_exp_moment z).1
  · simpa [he] using (hermite_exp_moment z).2

theorem he_exp_integrable (k : ℕ) (z : ℂ) :
    Integrable (fun x : ℝ => (he k x : ℂ) * Complex.exp (z * x)) (gaussianReal 0 1) := by
  have i := fun m => gauss_pow_exp_integrable m z
  rcases k with _ | _ | _ | _ | k
  · simpa [he] using i 0
  · simpa [he] using i 1
  · have := (i 2).sub (i 0); refine this.congr (ae_of_all _ fun x => ?_); simp [he]; ring
  · have := (i 3).sub ((i 1).const_mul 3); refine this.congr (ae_of_all _ fun x => ?_)
    simp [he]; ring
  · simp [he]

theorem he_pair (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) (p c : ℂ) :
    ∫ q : ℝ × ℝ, ((he a q.1 * he b q.2 : ℝ) : ℂ) * Complex.exp (p * q.1 + c * q.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      p ^ a * c ^ b * Complex.exp (p ^ 2 / 2 + c ^ 2 / 2) := by
  have e : ∀ q : ℝ × ℝ, ((he a q.1 * he b q.2 : ℝ) : ℂ) * Complex.exp (p * q.1 + c * q.2) =
      ((he a q.1 : ℂ) * Complex.exp (p * q.1)) * ((he b q.2 : ℂ) * Complex.exp (c * q.2)) :=
    fun q => by rw [Complex.exp_add]; push_cast; ring
  simp_rw [e]
  rw [integral_prod_mul (fun x : ℝ => (he a x : ℂ) * Complex.exp (p * x))
    (fun y : ℝ => (he b y : ℂ) * Complex.exp (c * y)), he_exp_moment a ha, he_exp_moment b hb,
    Complex.exp_add]
  ring

/-- The cubic Edgeworth weight of one row. -/
def rowWeight (κ : Fin 4 → ℝ) (q : ℝ × ℝ) : ℝ := ∑ a : Fin 4, κ a * (he a q.1 * he (3 - a) q.2)

theorem rowWeight_integrable (κ : Fin 4 → ℝ) (p c : ℂ) :
    Integrable (fun q : ℝ × ℝ => (rowWeight κ q : ℂ) * Complex.exp (p * q.1 + c * q.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hi : ∀ a ∈ (Finset.univ : Finset (Fin 4)), Integrable (fun q : ℝ × ℝ => ((κ a : ℂ) *
      (((he a q.1 * he (3 - a) q.2 : ℝ) : ℂ) * Complex.exp (p * q.1 + c * q.2))))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := fun a _ => by
    refine Integrable.const_mul ?_ _
    have := (he_exp_integrable a p).mul_prod (he_exp_integrable (3 - a) c)
    refine this.congr (ae_of_all _ fun q => ?_)
    simp only; rw [Complex.exp_add]; push_cast; ring
  have h := integrable_finset_sum (f := fun a (q : ℝ × ℝ) => (κ a : ℂ) *
      (((he a q.1 * he (3 - a) q.2 : ℝ) : ℂ) * Complex.exp (p * q.1 + c * q.2))) _ hi
  refine h.congr (ae_of_all _ fun q => ?_)
  simp only [rowWeight]; push_cast; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem rowWeight_transform (κ : Fin 4 → ℝ) (p c : ℂ) :
    ∫ q : ℝ × ℝ, (rowWeight κ q : ℂ) * Complex.exp (p * q.1 + c * q.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      Complex.exp (p ^ 2 / 2 + c ^ 2 / 2) * ∑ a : Fin 4, (κ a : ℂ) * (p ^ (a : ℕ) * c ^ (3 - (a : ℕ))) := by
  have hi : ∀ a : Fin 4, Integrable (fun q : ℝ × ℝ => ((κ a : ℂ) *
      (((he a q.1 * he (3 - a) q.2 : ℝ) : ℂ) * Complex.exp (p * q.1 + c * q.2))))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := fun a => by
    refine Integrable.const_mul ?_ _
    have := (he_exp_integrable a p).mul_prod (he_exp_integrable (3 - a) c)
    refine this.congr (ae_of_all _ fun q => ?_)
    simp only; rw [Complex.exp_add]; push_cast; ring
  have e : ∀ q : ℝ × ℝ, (rowWeight κ q : ℂ) * Complex.exp (p * q.1 + c * q.2) =
      ∑ a : Fin 4, (κ a : ℂ) * (((he a q.1 * he (3 - a) q.2 : ℝ) : ℂ) *
        Complex.exp (p * q.1 + c * q.2)) := fun q => by
    unfold rowWeight; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [e]
  rw [integral_finset_sum _ fun a _ => hi a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, he_pair a (3 - a) (by omega) (by omega)]
  ring

section Multiplier
variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- `V = W² - 1 - μ₃ W`. -/
def liftV (ν : ProbabilityMeasure ℝ) (w : ℝ) : ℝ := w ^ 2 - 1 - (∫ y, y ^ 3 ∂(ν : Measure ℝ)) * w

/-- `m_{ab} = E[W^a V^b]`. -/
def liftM (ν : ProbabilityMeasure ℝ) (a b : ℕ) : ℝ := ∫ w, w ^ a * liftV ν w ^ b ∂(ν : Measure ℝ)

theorem cont_integrable (weights : weightClass ν B) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (ν : Measure ℝ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrable_const C).mono' hf.aestronglyMeasurable
    ((weight_support weights).mono fun w hw => hC w ?_)
  exact ⟨by linarith [neg_abs_le w], by linarith [le_abs_self w]⟩

theorem liftV_sq_integral (weights : weightClass ν B) :
    ∫ w, liftV ν w ^ 2 ∂(ν : Measure ℝ) =
      (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 := by
  set m := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  have i := weight_pow_integrable weights
  have e : ∀ w : ℝ, liftV ν w ^ 2 =
      w ^ 4 + (-2 * m) * w ^ 3 + (m ^ 2 - 2) * w ^ 2 + (2 * m) * w ^ 1 + 1 := fun w => by
    unfold liftV; ring
  simp_rw [e]
  have a3 : Integrable (fun w : ℝ => (-2 * m) * w ^ 3) (ν : Measure ℝ) := (i 3).const_mul _
  have a2 : Integrable (fun w : ℝ => (m ^ 2 - 2) * w ^ 2) (ν : Measure ℝ) := (i 2).const_mul _
  have a1 : Integrable (fun w : ℝ => (2 * m) * w ^ 1) (ν : Measure ℝ) := (i 1).const_mul _
  have b1 : Integrable (fun w : ℝ => w ^ 4 + (-2 * m) * w ^ 3) (ν : Measure ℝ) := (i 4).add a3
  have b2 : Integrable (fun w : ℝ => w ^ 4 + (-2 * m) * w ^ 3 + (m ^ 2 - 2) * w ^ 2)
    (ν : Measure ℝ) := b1.add a2
  have b3 : Integrable (fun w : ℝ => w ^ 4 + (-2 * m) * w ^ 3 + (m ^ 2 - 2) * w ^ 2 +
    (2 * m) * w ^ 1) (ν : Measure ℝ) := b2.add a1
  rw [integral_add b3 (integrable_const 1), integral_add b2 a1, integral_add b1 a2,
    integral_add (i 4) a3, integral_const_mul, integral_const_mul, integral_const_mul]
  have w1 : ∫ w, w ^ 1 ∂(ν : Measure ℝ) = 0 := by simpa using weights.1
  rw [w1, weights.2.1]
  simp; ring

theorem liftM_eq_zero (weights : weightClass ν B)
    (hτ : (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 = 0)
    (a b : ℕ) (hb : 1 ≤ b) : liftM ν a b = 0 := by
  have hc : Continuous (liftV ν) := by unfold liftV; fun_prop
  have h0 : (fun w => liftV ν w ^ 2) =ᵐ[(ν : Measure ℝ)] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg _)
      (cont_integrable weights (hc.pow 2)), liftV_sq_integral weights, hτ]
  unfold liftM
  refine integral_eq_zero_of_ae (h0.mono fun w hw => ?_)
  simp only [Pi.zero_apply] at hw ⊢
  have : liftV ν w = 0 := by simpa using hw
  rw [this, zero_pow (by omega), mul_zero]

theorem lift_third_moment (weights : weightClass ν B) (s r : ℂ) :
    ∫ y, liftRow B s r y ^ 3 ∂(ν : Measure ℝ) =
      ∑ a : Fin 4, ((Nat.choose 3 a : ℕ) : ℂ) *
        ((s + r * ((∫ y, y ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ)) ^ (a : ℕ) * r ^ (3 - (a : ℕ))) *
          (liftM ν a (3 - a) : ℂ) := by
  set μ₃ := ∫ y, y ^ 3 ∂(ν : Measure ℝ) with hμ
  have hc : ∀ a b : ℕ, Continuous fun w : ℝ => w ^ a * liftV ν w ^ b := fun a b => by
    unfold liftV; fun_prop
  have hint : ∀ a : Fin 4, Integrable (fun w : ℝ => ((Nat.choose 3 a : ℕ) : ℂ) *
      ((s + r * (μ₃ : ℂ)) ^ (a : ℕ) * r ^ (3 - (a : ℕ))) *
        ((w ^ (a : ℕ) * liftV ν w ^ (3 - (a : ℕ)) : ℝ) : ℂ)) (ν : Measure ℝ) := fun a =>
    ((cont_integrable weights (hc a (3 - a))).ofReal).const_mul _
  have hae : ∀ᵐ y ∂(ν : Measure ℝ), liftRow B s r y ^ 3 =
      ∑ a : Fin 4, ((Nat.choose 3 a : ℕ) : ℂ) *
        ((s + r * (μ₃ : ℂ)) ^ (a : ℕ) * r ^ (3 - (a : ℕ))) *
          ((y ^ (a : ℕ) * liftV ν y ^ (3 - (a : ℕ)) : ℝ) : ℂ) :=
    (cut_ae_eq weights).mono fun y hy => by
      simp only [id] at hy
      unfold liftRow liftV
      rw [hy, ← hμ]
      simp only [Fin.sum_univ_four]
      have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
      have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
      have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
      have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      rw [h0, h1, h2, h3]
      push_cast
      simp [Nat.choose]
      ring
  rw [integral_congr_ae hae, integral_finset_sum _ fun a _ => hint a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_complex_ofReal]
  rfl

/-- **The Edgeworth row.** -/
theorem row_edgeworth (weights : weightClass ν B) (hB : 0 ≤ B) (s r : ℂ) :
    ∫ q : ℝ × ℝ, ((1 + rowWeight (fun a => (Nat.choose 3 a : ℝ) * liftM ν a (3 - a) /
          (6 * Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
            (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) ^ (3 - (a : ℕ)))) q : ℝ) : ℂ) *
        Complex.exp (s * q.1 + r * (((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ) * q.1 +
          ((Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) : ℝ)
            : ℂ) * q.2)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      Complex.exp ((∫ w, liftRow B s r w ^ 2 ∂(ν : Measure ℝ)) / 2) *
        (1 + (∫ w, liftRow B s r w ^ 3 ∂(ν : Measure ℝ)) / 6) := by
  set μ₃ := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  set μ₄ := ∫ w, w ^ 4 ∂(ν : Measure ℝ)
  set τ := Real.sqrt (μ₄ - 1 - μ₃ ^ 2)
  set κ : Fin 4 → ℝ := fun a => (Nat.choose 3 a : ℝ) * liftM ν a (3 - a) / (6 * τ ^ (3 - (a : ℕ)))
  set p : ℂ := s + r * μ₃
  set c : ℂ := r * τ
  have hexp : ∀ q : ℝ × ℝ, s * (q.1 : ℂ) + r * ((μ₃ : ℂ) * q.1 + (τ : ℂ) * q.2) =
      p * q.1 + c * q.2 := fun q => by simp only [p, c]; ring
  have hG := lift_gaussian_row weights hB s r
  have hG' : Complex.exp (p ^ 2 / 2 + c ^ 2 / 2) =
      Complex.exp ((∫ w, liftRow B s r w ^ 2 ∂(ν : Measure ℝ)) / 2) := by
    rw [← hG, ← gaussian_pair_mgf]
    congr 1; funext q; rw [hexp]
  have iE : Integrable (fun q : ℝ × ℝ => Complex.exp (p * q.1 + c * q.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have := (he_exp_integrable 0 p).mul_prod (he_exp_integrable 0 c)
    refine this.congr (ae_of_all _ fun q => ?_)
    simp only [he]; rw [Complex.exp_add]; push_cast; ring
  have iW : Integrable (fun q : ℝ × ℝ => (rowWeight κ q : ℂ) * Complex.exp (p * q.1 + c * q.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    rowWeight_integrable κ p c
  have e : ∀ q : ℝ × ℝ, ((1 + rowWeight κ q : ℝ) : ℂ) *
      Complex.exp (s * q.1 + r * ((μ₃ : ℂ) * q.1 + (τ : ℂ) * q.2)) =
      Complex.exp (p * q.1 + c * q.2) + (rowWeight κ q : ℂ) * Complex.exp (p * q.1 + c * q.2) :=
    fun q => by rw [hexp]; push_cast; ring
  simp_rw [e]
  rw [integral_add iE iW, rowWeight_transform, gaussian_pair_mgf, hG', ← mul_one_add]
  congr 1
  rw [lift_third_moment weights s r]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [κ, c, p]
  by_cases hτ : τ = 0
  · have hτ' : μ₄ - 1 - μ₃ ^ 2 = 0 := by
      have h0 : 0 ≤ μ₄ - 1 - μ₃ ^ 2 := by have := lift_cov_nonneg weights; linarith
      have := Real.sq_sqrt h0
      rw [← this]; simp only [τ] at hτ; rw [hτ]; ring
    fin_cases a
    · simp [liftM_eq_zero weights hτ' 0 3 (by norm_num), hτ]
    · simp [liftM_eq_zero weights hτ' 1 2 (by norm_num), hτ]
    · simp [liftM_eq_zero weights hτ' 2 1 (by norm_num), hτ]
    · simp [hτ]; ring
  · have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
    push_cast
    field_simp
    ring

end Multiplier

end Section811
end OrdinaryWildThreeHalves
