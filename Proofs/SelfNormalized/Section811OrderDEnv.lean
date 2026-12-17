/-
  §8.11, the order-`d` Edgeworth weight at all frequencies.
  * `lowSum_norm_le`: `‖lowSum d c‖ ≤ e (1 + Σ‖cᵢ‖)^d`;
  * `gaussVec_transform_d`, `edge_transform_eq_d`;
  * `edge_envelope_d`: `‖T_edge,d(ξ)‖ ≤ e^{qf(a)/2} e(1 + nK)^d e^{−π²λ‖ξ‖²}`,
    `K = e^{β₀ + dβ₁²/(4π²λ)}`.
-/
import SelfNormalized.Section811OrderD
import SelfNormalized.Section811Envelope
import SelfNormalized.Section811EdgeNoise

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem lowSum_norm_le {n : ℕ} (d : ℕ) (c : Fin n → ℂ) :
    ‖lowSum d c‖ ≤ Real.exp 1 * (1 + ∑ i, ‖c i‖) ^ d := by
  classical
  set X := ∑ i, ‖c i‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => norm_nonneg _
  set θ := 1 / (1 + X)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  unfold lowSum
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ d),
      ‖∏ i ∈ T, c i‖ ≤ (1 + X) ^ d * ∏ i ∈ T, (θ * ‖c i‖) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    rw [norm_prod, Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => norm_nonneg _) ?_
    have : (1 + X) ^ d * θ ^ T.card = (1 + X) ^ (d - T.card) := by
      simp only [θ, one_div, inv_pow]
      rw [← pow_sub₀ _ (by positivity) hT.2]
    rw [this]; exact one_le_pow₀ (by linarith)
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  calc (1 + X) ^ d * ∑ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ d),
        ∏ i ∈ T, (θ * ‖c i‖)
      ≤ (1 + X) ^ d * ∑ T ∈ (univ : Finset (Fin n)).powerset, ∏ i ∈ T, (θ * ‖c i‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun T _ _ => Finset.prod_nonneg fun i _ => by positivity)
          (by positivity)
    _ = (1 + X) ^ d * ∏ i, (1 + θ * ‖c i‖) := by rw [Finset.prod_one_add]
    _ ≤ (1 + X) ^ d * Real.exp (θ * X) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (prod_one_add_le_exp _ fun i => by positivity).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
    _ ≤ (1 + X) ^ d * Real.exp 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        simp only [θ]; rw [one_div_mul_eq_div, div_le_one (by linarith)]; linarith
    _ = _ := mul_comm _ _

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

theorem edgeρd_measurable (ν : ProbabilityMeasure ℝ) (d : ℕ) {n : ℕ} :
    Measurable (edgeρd (n := n) ν d) := by
  unfold edgeρd lowSum
  exact Finset.measurable_sum _ fun T _ => Finset.measurable_prod _ fun i _ =>
    (rowWeight_measurable _).comp (measurable_pi_apply i)

theorem gaussVec_transform_d (weights : weightClass ν B) (hB : 0 ≤ B) (d : ℕ) {k n : ℕ}
    (A R : Fin k → Vec n) (z : Fin k → ℂ) :
    ∫ x, (edgeρd ν d x : ℂ) * Complex.exp (∑ j, z j * (gaussVec ν A R x j : ℂ))
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (∏ i, Complex.exp ((∫ w, liftRow B (∑ j, z j * A j i) (∑ j, z j * R j i) w ^ 2
        ∂(ν : Measure ℝ)) / 2)) *
        lowSum d (fun i => (∫ w, liftRow B (∑ j, z j * A j i) (∑ j, z j * R j i) w ^ 3
          ∂(ν : Measure ℝ)) / 6) := by
  simp_rw [gaussVec_exp]
  exact edgeworth_vector_d weights hB d _ _

/-- **Order-`d` Edgeworth envelope** at all frequencies. -/
theorem edge_envelope_d (weights : weightClass ν B) (hB : 0 ≤ B) {d : ℕ} (hd : 1 ≤ d) {k n : ℕ}
    (A R : Fin k → Vec n) (a : Fin k → ℝ) {lam β₀ β₁ : ℝ} (hlam : 0 < lam)
    (h0 : 0 ≤ β₀) (h1 : 0 ≤ β₁)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x) (ξ : EuclideanSpace ℝ (Fin k))
    (hlin : ∀ i, ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ β₀ + β₁ * ‖ξ‖) :
    ‖∫ x, (edgeρd ν d x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
        (gaussVec ν A R x j : ℂ))
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        (Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d *
          Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2))) := by
  rw [gaussVec_transform_d weights hB d]
  have e : ∀ j, (a j : ℂ) - 2 * π * ξ j * I = (a j : ℂ) + ((-(2 * π * ξ j) : ℝ) : ℂ) * I :=
    fun j => by push_cast; ring
  simp_rw [e]
  rw [norm_mul, norm_gauss_part weights hB]
  simp_rw [← e]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 < π ^ 2 * lam / d := by positivity
  set t := ‖ξ‖
  set K := Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))
  have hcube := cube_exp_le h0 h1 (norm_nonneg ξ) hc
  have hsum : ∑ i, ‖(∫ w, liftRow B (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i)
      (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i) w ^ 3 ∂(ν : Measure ℝ)) / 6‖ ≤
      n * ((β₀ + β₁ * t) ^ 3 / 6) := by
    have : ∀ i, ‖(∫ w, liftRow B (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i)
        (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i) w ^ 3 ∂(ν : Measure ℝ)) / 6‖ ≤
        (β₀ + β₁ * t) ^ 3 / 6 := fun i => by
      rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_lift_third_le hB _ _ (hlin i)) (by norm_num)
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL := lowSum_norm_le d (fun i => (∫ w, liftRow B (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i)
      (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i) w ^ 3 ∂(ν : Measure ℝ)) / 6)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have p1 : 1 + n * ((β₀ + β₁ * t) ^ 3 / 6) ≤ (1 + n * K) * Real.exp (π ^ 2 * lam / d * t ^ 2) := by
    have h2 : 1 ≤ Real.exp (π ^ 2 * lam / d * t ^ 2) := Real.one_le_exp (by positivity)
    have h3 : n * ((β₀ + β₁ * t) ^ 3 / 6) ≤ n * (K * Real.exp (π ^ 2 * lam / d * t ^ 2)) :=
      mul_le_mul_of_nonneg_left hcube hn
    nlinarith [Real.exp_pos (π ^ 2 * lam / d * t ^ 2)]
  have pd : (1 + ∑ i, ‖(∫ w, liftRow B (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i)
      (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i) w ^ 3 ∂(ν : Measure ℝ)) / 6‖) ^ d ≤
      (1 + n * K) ^ d * Real.exp (π ^ 2 * lam * t ^ 2) := by
    have := pow_le_pow_left₀ (by positivity) ((add_le_add_left hsum 1).trans p1) d
    rw [mul_pow, ← Real.exp_nat_mul] at this
    refine this.trans (le_of_eq ?_)
    congr 2; field_simp
  have hq := hqf (fun j => -(2 * π * ξ j))
  have hs : ∑ j, (-(2 * π * ξ j)) ^ 2 = 4 * π ^ 2 * t ^ 2 := by
    rw [euclid_norm_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs] at hq
  have e1 : Real.exp ((qf (liftCov ν A R) a - qf (liftCov ν A R) (fun j => -(2 * π * ξ j))) / 2) ≤
      Real.exp (qf (liftCov ν A R) a / 2) * Real.exp (-(2 * π ^ 2 * lam * t ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  calc _ ≤ (Real.exp (qf (liftCov ν A R) a / 2) * Real.exp (-(2 * π ^ 2 * lam * t ^ 2))) *
        (Real.exp 1 * ((1 + n * K) ^ d * Real.exp (π ^ 2 * lam * t ^ 2))) :=
        mul_le_mul e1 (hL.trans (mul_le_mul_of_nonneg_left pd (Real.exp_pos _).le))
          (norm_nonneg _) (by positivity)
    _ = _ := by
        have : Real.exp (-(2 * π ^ 2 * lam * t ^ 2)) * Real.exp (π ^ 2 * lam * t ^ 2) =
            Real.exp (-(π ^ 2 * lam * t ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
        rw [← this]; ring

theorem lowSum_abs_le {n : ℕ} (d : ℕ) (q : Fin n → ℝ) :
    |lowSum d q| ≤ ∑ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ d),
      ∏ i ∈ T, |q i| := by
  unfold lowSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun T _ => Finset.abs_prod _ _

theorem edge_exp_integrable_d (d : ℕ) {k n : ℕ} (A R : Fin k → Vec n) (a : Fin k → ℝ) :
    Integrable (fun x => |edgeρd ν d x| * ∏ j, Real.exp (a j * gaussVec ν A R x j))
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
  set 𝒯 := (univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ d)
  set F : Finset (Fin n) → Fin n → ℝ × ℝ → ℝ := fun T l q =>
    if l ∈ T then |rowWeight (edgeκ ν) q| * e l q else e l q
  have iE : ∀ l, Integrable (e l) volume := fun l => pair_exp_integrable (p l) (c l)
  have iF : ∀ T l, Integrable (F T l) volume := fun T l => by
    simp only [F]; split_ifs
    · exact rowWeight_abs_exp_integrable _ _ _
    · exact iE l
  have hbound : Integrable (fun x : Fin n → ℝ × ℝ => ∑ T ∈ 𝒯, ∏ l, F T l (x l)) volume :=
    integrable_finset_sum _ fun T _ => Integrable.fintype_prod (iF T)
  have hvol : (volume : Measure (Fin n → ℝ × ℝ)) =
      Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1) := rfl
  rw [← hvol]
  refine hbound.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((edgeρd_measurable ν d).abs.mul (Finset.measurable_prod _ fun j _ =>
      (measurable_const.mul ((measurable_pi_apply j).comp (gaussVec_measurable ν A R))).exp))
      |>.aestronglyMeasurable
  · rw [hprod, Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_nonneg (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
    have hF : ∀ T, ∏ l, F T l (x l) = (∏ i ∈ T, |rowWeight (edgeκ ν) (x i)|) * ∏ l, e l (x l) := by
      intro T
      have : ∀ l, F T l (x l) = (if l ∈ T then |rowWeight (edgeκ ν) (x l)| else 1) * e l (x l) :=
        fun l => by simp only [F]; split_ifs <;> ring
      simp_rw [this]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [hF]
    rw [← Finset.sum_mul]
    have h0 : 0 ≤ ∏ l, e l (x l) := Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (lowSum_abs_le d _) h0

theorem edgeρd_sq_integrable (d : ℕ) {n : ℕ} :
    Integrable (fun x => edgeρd ν d x ^ 2)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  classical
  let ms : MeasureSpace (ℝ × ℝ) := ⟨(gaussianReal 0 1).prod (gaussianReal 0 1)⟩
  haveI : IsProbabilityMeasure (volume : Measure (ℝ × ℝ)) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  have hvol : (volume : Measure (Fin n → ℝ × ℝ)) =
      Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1) := rfl
  set 𝒯 := (univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ d)
  set F : Finset (Fin n) → Fin n → ℝ × ℝ → ℝ := fun T l q =>
    if l ∈ T then rowWeight (edgeκ ν) q ^ 2 else 1
  have iF : ∀ T l, Integrable (F T l) volume := fun T l => by
    simp only [F]; split_ifs
    · exact rowWeight_sq_integrable _
    · exact integrable_const _
  have hb : Integrable (fun x : Fin n → ℝ × ℝ => (𝒯.card : ℝ) * ∑ T ∈ 𝒯, ∏ l, F T l (x l)) volume :=
    (integrable_finset_sum _ fun T _ => Integrable.fintype_prod (iF T)).const_mul _
  rw [← hvol]
  refine hb.mono' ((edgeρd_measurable ν d).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hF : ∀ T, ∏ l, F T l (x l) = (∏ i ∈ T, rowWeight (edgeκ ν) (x i)) ^ 2 := by
    intro T
    have : ∀ l, F T l (x l) = if l ∈ T then rowWeight (edgeκ ν) (x l) ^ 2 else 1 :=
      fun l => by simp only [F]
    simp_rw [this]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow]
  simp_rw [hF]
  unfold edgeρd lowSum
  exact sq_sum_le_card_mul_sum_sq

theorem edgeρd_memLp (d : ℕ) {n : ℕ} :
    MemLp (edgeρd ν d) 2
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (memLp_two_iff_integrable_sq (edgeρd_measurable ν d).aestronglyMeasurable).mpr
    (edgeρd_sq_integrable d)

end Section811
end OrdinaryWildThreeHalves
