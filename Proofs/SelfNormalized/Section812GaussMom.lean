/-
  §8.12, moments of a standard Gaussian vector `ξ ~ N(0, I)` on `ι → ℝ`:
  products of coordinate functions factor (`pi_prod_integral`), the law is symmetric
  (`pi_map_neg`, so odd functions integrate to `0`), `E ξₐ ξ_b = δₐ_b` (`coord_mom2`), and
  fourth moments are finite with `E ‖ξ‖⁴ ≤ 3 |ι|⁴` (`norm4_integral_le`).
-/
import SelfNormalized.Section812Jet4

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ι : Type*} [Fintype ι]

/-- The standard Gaussian law on `ι → ℝ`. -/
abbrev stdPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1

instance : IsProbabilityMeasure (stdPi ι) := Measure.pi.instIsProbabilityMeasure _

theorem pi_prod_integral (g : ι → ℝ → ℝ) :
    ∫ ξ, ∏ i, g i (ξ i) ∂(stdPi ι) = ∏ i, ∫ x, g i x ∂(gaussianReal 0 1) := by
  let ms : ∀ _ : ι, MeasureSpace ℝ := fun _ => ⟨gaussianReal 0 1⟩
  exact @integral_fintype_prod_eq_prod ℝ _ ι _ (fun _ => ℝ) g ms
    (fun _ => inferInstanceAs (SigmaFinite (gaussianReal 0 1)))

theorem gauss_map_neg : (gaussianReal 0 1).map (fun y : ℝ => -y) = gaussianReal 0 1 := by
  have := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
  simp only [neg_mul, one_mul, mul_zero] at this
  rw [this]; congr 1; simp

theorem pi_map_neg : (stdPi ι).map (fun ξ => -ξ) = stdPi ι := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs)]
  have : (fun ξ : ι → ℝ => -ξ) ⁻¹' Set.univ.pi s = Set.univ.pi fun i => (fun y : ℝ => -y) ⁻¹' s i := by
    ext ξ; simp
  rw [this, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply measurable_neg (hs i), gauss_map_neg]

/-- Odd functions integrate to zero against `N(0, I)`. -/
theorem odd_integral_zero (g : (ι → ℝ) → ℝ) (hodd : ∀ ξ, g (-ξ) = -g ξ) :
    ∫ ξ, g ξ ∂(stdPi ι) = 0 := by
  have h : ∫ ξ, g ξ ∂(stdPi ι) = ∫ ξ, g (-ξ) ∂(stdPi ι) := by
    conv_lhs => rw [← pi_map_neg]
    exact integral_map_equiv (MeasurableEquiv.neg (ι → ℝ)) g
  rw [show (fun ξ => g (-ξ)) = fun ξ => -g ξ from funext hodd, integral_neg] at h
  linarith

theorem stdPi_map_eval (a : ι) : (stdPi ι).map (fun ξ => ξ a) = gaussianReal 0 1 := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply a) hs]
  have : (fun ξ : ι → ℝ => ξ a) ⁻¹' s =
      Set.univ.pi (Function.update (fun _ => Set.univ) a s) := Set.eval_preimage
  rw [this, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  simp only [Function.update_self]
  rw [Finset.prod_eq_one fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; exact measure_univ, mul_one]

theorem coord_integrable (a : ι) {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun ξ : ι → ℝ => f (ξ a)) (stdPi ι) := by
  rw [← stdPi_map_eval a] at hf
  exact hf.comp_measurable (measurable_pi_apply a)

theorem coord_pow_integrable (a : ι) (m : ℕ) :
    Integrable (fun ξ : ι → ℝ => ξ a ^ m) (stdPi ι) :=
  coord_integrable a (gauss_pow_integrable m)

theorem coord_integral (a : ι) (f : ℝ → ℝ) (hf : AEStronglyMeasurable f (gaussianReal 0 1)) :
    ∫ ξ, f (ξ a) ∂(stdPi ι) = ∫ x, f x ∂(gaussianReal 0 1) := by
  rw [← stdPi_map_eval a] at hf ⊢
  rw [integral_map (measurable_pi_apply a).aemeasurable hf]

theorem gauss_mean : ∫ x, x ∂(gaussianReal 0 1) = 0 := by
  have := gauss_moment 1 (by norm_num); simpa [gaussQ, gaussP] using this

theorem gauss_second : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have := gauss_moment 2 (by norm_num); simpa [gaussQ, gaussP] using this

theorem gauss_fourth : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have := gauss_moment 4 (by norm_num); simpa [gaussQ] using this

theorem coord_mom2 [DecidableEq ι] (a b : ι) :
    ∫ ξ, ξ a * ξ b ∂(stdPi ι) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h
    calc ∫ ξ, ξ a * ξ a ∂(stdPi ι) = ∫ ξ, (fun x : ℝ => x ^ 2) (ξ a) ∂(stdPi ι) := by
          congr 1; funext ξ; simp only; ring
      _ = ∫ x, x ^ 2 ∂(gaussianReal 0 1) :=
          coord_integral a (fun x : ℝ => x ^ 2) (continuous_pow 2).aestronglyMeasurable
      _ = 1 := gauss_second
  · have e : (fun ξ : ι → ℝ => ξ a * ξ b) = fun ξ => ∏ i,
        (fun i (x : ℝ) => if i = a then x else if i = b then x else 1) i (ξ i) := by
      funext ξ
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ b⟩)]
      rw [Finset.prod_eq_one fun i hi => by
        have h1 := Finset.ne_of_mem_erase hi
        have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        simp [h1, h2]]
      simp [Ne.symm h]
    rw [e]
    refine (pi_prod_integral (ι := ι) (fun i x => if i = a then x else if i = b then x else 1)).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [if_true]
    rw [gauss_mean, zero_mul]

theorem norm_le_sum_abs (ξ : ι → ℝ) : ‖ξ‖ ≤ ∑ a, |ξ a| := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _)).2 fun a => ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun a => |ξ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

theorem norm4_le (ξ : ι → ℝ) : ‖ξ‖ ^ 4 ≤ (Fintype.card ι : ℝ) ^ 3 * ∑ a, ξ a ^ 4 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : ‖ξ‖ = 0 := by rw [norm_eq_zero]; exact Subsingleton.elim _ _
    rw [this]; simp
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun a => |ξ a|)
    (fun _ _ => abs_nonneg _) 3
  rw [Finset.card_univ, div_le_iff₀ (by positivity)] at h
  simp only [pow_abs] at h
  have h4 : ∀ a, |ξ a| ^ 4 = ξ a ^ 4 := fun a => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  calc ‖ξ‖ ^ 4 ≤ (∑ a, |ξ a|) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_sum_abs ξ) 4
    _ ≤ (∑ a, |ξ a| ^ 4) * (Fintype.card ι : ℝ) ^ 3 := by simpa using h
    _ = (Fintype.card ι : ℝ) ^ 3 * ∑ a, ξ a ^ 4 := by
        rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun a _ => h4 a

theorem norm4_integrable : Integrable (fun ξ : ι → ℝ => ‖ξ‖ ^ 4) (stdPi ι) := by
  refine Integrable.mono' ((integrable_finset_sum Finset.univ fun a _ =>
    coord_pow_integrable a 4).const_mul ((Fintype.card ι : ℝ) ^ 3))
    (continuous_norm.pow 4).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm4_le ξ

theorem norm4_integral_le : ∫ ξ, ‖ξ‖ ^ 4 ∂(stdPi ι) ≤ 3 * (Fintype.card ι : ℝ) ^ 4 := by
  calc ∫ ξ, ‖ξ‖ ^ 4 ∂(stdPi ι) ≤ ∫ ξ, (Fintype.card ι : ℝ) ^ 3 * ∑ a, ξ a ^ 4 ∂(stdPi ι) :=
        integral_mono norm4_integrable ((integrable_finset_sum Finset.univ fun a _ =>
          coord_pow_integrable a 4).const_mul _) norm4_le
    _ = (Fintype.card ι : ℝ) ^ 3 * ∑ a : ι, (3 : ℝ) := by
        rw [integral_const_mul, integral_finset_sum Finset.univ fun a _ => coord_pow_integrable a 4]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [coord_integral a (fun x : ℝ => x ^ 4) (continuous_pow 4).aestronglyMeasurable,
          gauss_fourth]
    _ = 3 * (Fintype.card ι : ℝ) ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem normpow_integrable (m : ℕ) (hm : m ≤ 4) :
    Integrable (fun ξ : ι → ℝ => ‖ξ‖ ^ m) (stdPi ι) := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add norm4_integrable)
    (continuous_norm.pow m).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
  rcases le_or_lt ‖ξ‖ 1 with h | h
  · have : ‖ξ‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    linarith [pow_nonneg (norm_nonneg ξ) 4]
  · have : ‖ξ‖ ^ m ≤ ‖ξ‖ ^ 4 := pow_le_pow_right₀ h.le hm
    linarith

end Section811
end OrdinaryWildThreeHalves
