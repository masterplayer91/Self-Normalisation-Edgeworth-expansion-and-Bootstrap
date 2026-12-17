/-
  §8.11, row damping at every quadratic frequency under (M1).
  * `quadCF_sub_le`: `‖quadCF t u v − quadCF 0 u v‖ ≤ e^{|t|B} − 1`;
  * `allv_damping`: for small real tilts, `‖E e^{tW} e^{i(uW+vW²)}‖ ≤ Z(t) e^{−c min(u², u₁²)}`
    for **all** `u, v` (low `v`: `quad_row_damping`; large `v`: (M1) plus the tilt transfer).
-/
import SelfNormalized.Section811StripBound
import SelfNormalized.Section811LiftedTransform

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem quadCF_integrand_integrable {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (t u v : ℝ) : Integrable (fun w => (Real.exp (t * w) : ℂ) * Complex.exp ((qPhase u v w : ℂ) * I))
      (ν : Measure ℝ) := by
  have i0c : Integrable (fun w => ((Real.exp (t * w) : ℝ) : ℂ)) (ν : Measure ℝ) :=
    (exp_tilt_integrable weights t).ofReal
  refine i0c.norm.mono' ?_ (ae_of_all _ fun w => ?_)
  · exact (Continuous.aestronglyMeasurable (by unfold qPhase; fun_prop))
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem quadCF_sub_le {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (t u v : ℝ) : ‖quadCF ν t u v - quadCF ν 0 u v‖ ≤ Real.exp (|t| * B) - 1 := by
  unfold quadCF
  rw [← integral_sub (quadCF_integrand_integrable weights t u v)
    (quadCF_integrand_integrable weights 0 u v)]
  have hb : ∀ᵐ w ∂(ν : Measure ℝ),
      ‖(Real.exp (t * w) : ℂ) * Complex.exp ((qPhase u v w : ℂ) * I) -
        (Real.exp (0 * w) : ℂ) * Complex.exp ((qPhase u v w : ℂ) * I)‖ ≤ Real.exp (|t| * B) - 1 :=
    (weight_support weights).mono fun w hw => by
      rw [← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, zero_mul, Real.exp_zero,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have htw : |t * w| ≤ |t| * B := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      rw [abs_le] at htw ⊢
      constructor
      · have := Real.add_one_le_exp (t * w)
        have h2 := Real.add_one_le_exp (|t| * B)
        have h3 : Real.exp (-(|t| * B)) ≤ Real.exp (t * w) := Real.exp_le_exp.mpr htw.1
        have h4 := Real.add_one_le_exp (-(|t| * B))
        have h5 : Real.exp (-(|t| * B)) * Real.exp (|t| * B) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (|t| * B), Real.exp_pos (-(|t| * B))]
      · linarith [Real.exp_le_exp.mpr htw.2]
  calc _ ≤ ∫ _w, (Real.exp (|t| * B) - 1) ∂(ν : Measure ℝ) :=
        norm_integral_le_of_norm_le (integrable_const _) hb
    _ = _ := by simp

/-- **Row damping at every quadratic frequency** under (M1), for small real tilts. -/
theorem allv_damping {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) (hM1 : CramerM1 ν) :
    ∃ T₀ c u₁ : ℝ, 0 < T₀ ∧ 0 < c ∧ 0 < u₁ ∧ ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))) := by
  obtain ⟨c₀, v₀, u₁, hc₀, hv₀, hu₁, hd⟩ := quad_row_damping ν weights hac hB (T := 1) zero_le_one
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := hM1 v₀ hv₀
  set δ := (1 - ρ) / 8 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set T₀ := min 1 (Real.log (1 + δ) / B) with hT₀
  have hlog : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hT₀p : 0 < T₀ := lt_min one_pos (div_pos hlog hB)
  set q := (1 + ρ) / 2 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  have hlq : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  set c := min c₀ (-Real.log q / u₁ ^ 2) with hc
  have hcp : 0 < c := lt_min hc₀ (by positivity)
  refine ⟨T₀, c, u₁, hT₀p, hcp, hu₁, fun t ht u v => ?_⟩
  have hZ : 0 < tiltNorm ν t := tiltNorm_pos ν t weights
  have hmin0 : 0 ≤ min (u ^ 2) (u₁ ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  by_cases hv : |v| ≤ v₀
  · refine (hd t (ht.trans (min_le_left _ _)) u v hv).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hZ.le)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hmin0)
  · have hε : v₀ ≤ |u| + |v| := by linarith [abs_nonneg u]
    have h0 := hρ u v hε
    have hs := quadCF_sub_le weights t u v
    have hexp : Real.exp (|t| * B) ≤ 1 + δ := by
      have : |t| * B ≤ Real.log (1 + δ) := by
        have := ht.trans (min_le_right _ _)
        rw [le_div_iff₀ hB] at this; exact this
      calc Real.exp (|t| * B) ≤ Real.exp (Real.log (1 + δ)) := Real.exp_le_exp.mpr this
        _ = 1 + δ := Real.exp_log (by linarith)
    have hlow : 1 / (1 + δ) ≤ tiltNorm ν t := by
      have := tiltNorm_lower ν weights (le_refl |t|) hB.le
      refine le_trans ?_ this
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hexp
    have hnorm : ‖quadCF ν t u v‖ ≤ ρ + δ := by
      have := norm_sub_norm_le (quadCF ν t u v) (quadCF ν 0 u v)
      linarith
    -- ρ + δ ≤ q / (1+δ) ≤ q · Z(t)
    have key : ρ + δ ≤ q * (1 / (1 + δ)) := by
      rw [mul_one_div, le_div_iff₀ (by linarith), hq, hδ]
      nlinarith [hρ0, hρ1]
    have hqe : q ≤ Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))) := by
      have : c * min (u ^ 2) (u₁ ^ 2) ≤ -Real.log q := by
        calc c * min (u ^ 2) (u₁ ^ 2) ≤ (-Real.log q / u₁ ^ 2) * u₁ ^ 2 :=
              mul_le_mul (min_le_right _ _) (min_le_right _ _) hmin0 (by positivity)
          _ = -Real.log q := by field_simp
      calc q = Real.exp (-(-Real.log q)) := by rw [neg_neg, Real.exp_log hq0]
        _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg this)
    calc ‖quadCF ν t u v‖ ≤ q * (1 / (1 + δ)) := hnorm.trans key
      _ ≤ q * tiltNorm ν t := mul_le_mul_of_nonneg_left hlow hq0.le
      _ ≤ Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))) * tiltNorm ν t :=
          mul_le_mul_of_nonneg_right hqe hZ.le
      _ = _ := mul_comm _ _

end Section811
end OrdinaryWildThreeHalves
