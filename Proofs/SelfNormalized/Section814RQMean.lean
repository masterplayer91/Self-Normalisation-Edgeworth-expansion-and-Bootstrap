/-
  Size of a bundled row-quadratic width: `rqVar F = Σ E ψ + Σ_k (Σ E φ² + (Σ |E φ|)²)`, and
  `rqMean ≤ Kθ · rqVar` with `Kθ = 2e² + 16 e⁴ B² θ² Σ aᵢ² + 4`.
-/
import SelfNormalized.Section814RQBundle
import SelfNormalized.Section814ColRQ

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

theorem sq_integral_abs_le (ν : ProbabilityMeasure ℝ) {f : ℝ → ℝ}
    (hf : Integrable f (ν : Measure ℝ)) (hf2 : Integrable (fun y => f y ^ 2) (ν : Measure ℝ)) :
    (∫ y, |f y| ∂(ν : Measure ℝ)) ^ 2 ≤ ∫ y, f y ^ 2 ∂(ν : Measure ℝ) := by
  set m := ∫ y, |f y| ∂(ν : Measure ℝ)
  have h0 : 0 ≤ ∫ y, (|f y| - m) ^ 2 ∂(ν : Measure ℝ) := integral_nonneg fun y => sq_nonneg _
  have e : ∀ y, (|f y| - m) ^ 2 = f y ^ 2 - 2 * m * |f y| + m ^ 2 := fun y => by
    rw [sub_sq, sq_abs]; ring
  simp only [e] at h0
  have ha : Integrable (fun y => |f y|) (ν : Measure ℝ) := hf.abs
  have hI : ∫ y, (f y ^ 2 - 2 * m * |f y| + m ^ 2) ∂(ν : Measure ℝ) =
      ∫ y, f y ^ 2 ∂(ν : Measure ℝ) - 2 * m * m + m ^ 2 := by
    rw [integral_add (f := fun y => f y ^ 2 - 2 * m * |f y|) (g := fun _ => m ^ 2)
      (hf2.sub (ha.const_mul _)) (integrable_const _),
      integral_sub (f := fun y => f y ^ 2) (g := fun y => 2 * m * |f y|) hf2 (ha.const_mul _),
      integral_mul_left, integral_const]
    simp [m]
  rw [hI] at h0
  nlinarith

namespace RQ

/-- Size of a width under the untilted law. -/
def rqVar (ν : ProbabilityMeasure ℝ) (F : RQ n) : ℝ :=
  ∑ i, ∫ y, F.ψ i y ∂(ν : Measure ℝ) +
    ∑ k, (∑ i, ∫ y, F.φ k i y ^ 2 ∂(ν : Measure ℝ) + (∑ i, |∫ y, F.φ k i y ∂(ν : Measure ℝ)|) ^ 2)

theorem rqMean_le (ν : ProbabilityMeasure ℝ) {F : RQ n} (hF : F.Good ν) {B : ℝ} (hB : 0 ≤ B)
    (a : Vec n) (θ : ℝ) (J : Finset (Fin n)) :
    rqMean ν B a θ J F.ψ F.φ ≤
      (2 * Real.exp 2 + 16 * Real.exp 2 ^ 2 * B ^ 2 * θ ^ 2 * ∑ i, a i ^ 2 + 4) * F.rqVar ν := by
  unfold rqMean rqVar
  set e := Real.exp 2
  have he : 0 ≤ e := (Real.exp_pos 2).le
  set K := 2 * e + 16 * e ^ 2 * B ^ 2 * θ ^ 2 * ∑ i, a i ^ 2 + 4
  have hA : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hK0 : 0 ≤ 16 * e ^ 2 * B ^ 2 * θ ^ 2 * ∑ i, a i ^ 2 := by positivity
  have hEψ : ∀ i, 0 ≤ ∫ y, F.ψ i y ∂(ν : Measure ℝ) := fun i => integral_nonneg (hF.ψ0 i)
  have hEφ2 : ∀ k i, 0 ≤ ∫ y, F.φ k i y ^ 2 ∂(ν : Measure ℝ) :=
    fun k i => integral_nonneg fun y => sq_nonneg _
  -- ψ part
  have hψ : e * ∑ i ∈ J, ∫ y, F.ψ i y ∂(ν : Measure ℝ) ≤ K * ∑ i, ∫ y, F.ψ i y ∂(ν : Measure ℝ) := by
    have h1 : ∑ i ∈ J, ∫ y, F.ψ i y ∂(ν : Measure ℝ) ≤ ∑ i, ∫ y, F.ψ i y ∂(ν : Measure ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hEψ i
    have h2 : 0 ≤ ∑ i, ∫ y, F.ψ i y ∂(ν : Measure ℝ) := sum_nonneg fun i _ => hEψ i
    have : e ≤ K := by show e ≤ 2 * e + 16 * e ^ 2 * B ^ 2 * θ ^ 2 * ∑ i, a i ^ 2 + 4; linarith
    calc _ ≤ e * ∑ i, ∫ y, F.ψ i y ∂(ν : Measure ℝ) := mul_le_mul_of_nonneg_left h1 he
      _ ≤ _ := mul_le_mul_of_nonneg_right this h2
  -- φ part, per k
  have hφ : ∀ k, 2 * (e * ∑ i ∈ J, ∫ y, F.φ k i y ^ 2 ∂(ν : Measure ℝ) +
      (∑ i ∈ J, (|∫ y, F.φ k i y ∂(ν : Measure ℝ)| +
        2 * e * (|θ * a i| * B) * ∫ y, |F.φ k i y| ∂(ν : Measure ℝ))) ^ 2) ≤
      K * (∑ i, ∫ y, F.φ k i y ^ 2 ∂(ν : Measure ℝ) +
        (∑ i, |∫ y, F.φ k i y ∂(ν : Measure ℝ)|) ^ 2) := fun k => by
    set V := ∑ i, ∫ y, F.φ k i y ^ 2 ∂(ν : Measure ℝ)
    set X := ∑ i, |∫ y, F.φ k i y ∂(ν : Measure ℝ)|
    have hV0 : 0 ≤ V := sum_nonneg fun i _ => hEφ2 k i
    have hVJ : ∑ i ∈ J, ∫ y, F.φ k i y ^ 2 ∂(ν : Measure ℝ) ≤ V :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hEφ2 k i
    set XJ := ∑ i ∈ J, |∫ y, F.φ k i y ∂(ν : Measure ℝ)|
    have hXJ0 : 0 ≤ XJ := sum_nonneg fun i _ => abs_nonneg _
    have hXJ : XJ ≤ X := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => abs_nonneg _
    set Y := ∑ i ∈ J, 2 * e * (|θ * a i| * B) * ∫ y, |F.φ k i y| ∂(ν : Measure ℝ)
    have hsplit : ∑ i ∈ J, (|∫ y, F.φ k i y ∂(ν : Measure ℝ)| +
        2 * e * (|θ * a i| * B) * ∫ y, |F.φ k i y| ∂(ν : Measure ℝ)) = XJ + Y := sum_add_distrib
    rw [hsplit]
    -- Cauchy–Schwarz for Y
    have hY : Y ^ 2 ≤ 4 * e ^ 2 * B ^ 2 * θ ^ 2 * (∑ i, a i ^ 2) * V := by
      have cs2 : (∑ i ∈ J, |a i| * ∫ y, |F.φ k i y| ∂(ν : Measure ℝ)) ^ 2 ≤
          (∑ i, a i ^ 2) * ∑ i, (∫ y, |F.φ k i y| ∂(ν : Measure ℝ)) ^ 2 := by
        have h1 : (∑ i ∈ J, |a i| * ∫ y, |F.φ k i y| ∂(ν : Measure ℝ)) ^ 2 ≤
            (∑ i ∈ J, |a i| ^ 2) * ∑ i ∈ J, (∫ y, |F.φ k i y| ∂(ν : Measure ℝ)) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        refine h1.trans (mul_le_mul ?_ ?_ (sum_nonneg fun i _ => sq_nonneg _)
          (sum_nonneg fun i _ => sq_nonneg _))
        · simp only [sq_abs]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
        · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
      have hE : ∑ i, (∫ y, |F.φ k i y| ∂(ν : Measure ℝ)) ^ 2 ≤ V :=
        sum_le_sum fun i _ => sq_integral_abs_le ν (hF.φi k i) (hF.φ2 k i)
      have eY : Y = 2 * e * |θ| * B * ∑ i ∈ J, |a i| * ∫ y, |F.φ k i y| ∂(ν : Measure ℝ) := by
        simp only [Y, mul_sum, abs_mul]; refine sum_congr rfl fun i _ => by ring
      rw [eY, mul_pow]
      have hc : 0 ≤ (2 * e * |θ| * B) ^ 2 := sq_nonneg _
      calc (2 * e * |θ| * B) ^ 2 * (∑ i ∈ J, |a i| * ∫ y, |F.φ k i y| ∂(ν : Measure ℝ)) ^ 2
          ≤ (2 * e * |θ| * B) ^ 2 * ((∑ i, a i ^ 2) * V) :=
            mul_le_mul_of_nonneg_left (cs2.trans (mul_le_mul_of_nonneg_left hE hA)) hc
        _ = _ := by rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    have hXY : (XJ + Y) ^ 2 ≤ 2 * XJ ^ 2 + 2 * Y ^ 2 := by nlinarith [sq_nonneg (XJ - Y)]
    have hXX : XJ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hXJ0 hXJ 2
    have hW : 0 ≤ 4 * e ^ 2 * B ^ 2 * θ ^ 2 * (∑ i, a i ^ 2) * V := by positivity
    have : e * ∑ i ∈ J, ∫ y, F.φ k i y ^ 2 ∂(ν : Measure ℝ) ≤ e * V :=
      mul_le_mul_of_nonneg_left hVJ he
    have hX0 : 0 ≤ X ^ 2 := sq_nonneg _
    have eK : K * (V + X ^ 2) = 2 * e * V + 16 * e ^ 2 * B ^ 2 * θ ^ 2 * (∑ i, a i ^ 2) * V +
        4 * V + K * X ^ 2 := by simp only [K]; ring
    have h4K : 4 ≤ K := by show 4 ≤ 2 * e + 16 * e ^ 2 * B ^ 2 * θ ^ 2 * ∑ i, a i ^ 2 + 4; linarith
    have hKX : 4 * X ^ 2 ≤ K * X ^ 2 := mul_le_mul_of_nonneg_right h4K hX0
    rw [eK]
    nlinarith
  have := sum_le_sum fun k (_ : k ∈ (univ : Finset F.ι)) => hφ k
  rw [← mul_sum] at this
  rw [mul_add, ← mul_sum] at *
  linarith

theorem rqVar_add (ν : ProbabilityMeasure ℝ) {F G : RQ n} (hF : F.Good ν) (hG : G.Good ν) :
    (F.add G).rqVar ν = F.rqVar ν + G.rqVar ν := by
  unfold rqVar
  show ∑ i, ∫ y, (F.ψ i y + G.ψ i y) ∂(ν : Measure ℝ) + ∑ k : F.ι ⊕ G.ι, _ = _
  rw [Fintype.sum_sum_type]
  have : ∀ i, ∫ y, (F.ψ i y + G.ψ i y) ∂(ν : Measure ℝ) =
      ∫ y, F.ψ i y ∂(ν : Measure ℝ) + ∫ y, G.ψ i y ∂(ν : Measure ℝ) :=
    fun i => integral_add (hF.ψi i) (hG.ψi i)
  simp only [this, sum_add_distrib]
  simp only [add, mk', Sum.elim_inl, Sum.elim_inr]
  ring

theorem rqVar_smul (ν : ProbabilityMeasure ℝ) (F : RQ n) {c : ℝ} (hc : 0 ≤ c) :
    (F.smul c).rqVar ν = c * F.rqVar ν := by
  unfold rqVar
  show ∑ i, ∫ y, c * F.ψ i y ∂(ν : Measure ℝ) +
    ∑ k, (∑ i, ∫ y, (Real.sqrt c * F.φ k i y) ^ 2 ∂(ν : Measure ℝ) +
      (∑ i, |∫ y, Real.sqrt c * F.φ k i y ∂(ν : Measure ℝ)|) ^ 2) = _
  simp only [mul_pow, Real.sq_sqrt hc, integral_mul_left, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg c), ← mul_sum, Real.sq_sqrt hc]
  rw [mul_add, Finset.mul_sum (univ : Finset F.ι)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  ring

theorem rqVar_const (ν : ProbabilityMeasure ℝ) (hn : 0 < n) (C : ℝ) :
    (const C : RQ n).rqVar ν = C := by
  unfold rqVar
  show ∑ i : Fin n, ∫ y, C / n ∂(ν : Measure ℝ) + ∑ k : Empty, ((∑ i : Fin n, ∫ y, (0:ℝ) ^ 2 ∂(ν : Measure ℝ)) + (∑ i : Fin n, |∫ y, (0:ℝ) ∂(ν : Measure ℝ)|) ^ 2) = C
  simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.univ_eq_empty, sum_empty, add_zero]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

end RQ

end Section811
end OrdinaryWildThreeHalves
