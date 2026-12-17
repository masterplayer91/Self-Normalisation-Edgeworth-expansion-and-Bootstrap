import Wild45.Match
open scoped ENNReal NNReal BigOperators
set_option maxHeartbeats 8000000
section
/-! Moment calculations for the two-run wild multipliers. -/

namespace SelfNormalized.WildWeights

open MeasureTheory

/-- The second multiplier is a mixture of two adjacent uniform intervals.
With c = √6 these are [1-c,1] and [1,1+c], with probabilities
(c+2)/(2c) and (c-2)/(2c). The displayed expression integrates against
their actual piecewise constant density. -/
noncomputable def runTwoExpectation (f : ℝ → ℝ) : ℝ :=
  let c := Real.sqrt 6
  ((c+2)/(2*c^2)) * (∫ z in (1-c)..1, f z) +
    ((c-2)/(2*c^2)) * (∫ z in (1:ℝ)..(1+c), f z)

/-- The original two-point part has d₋=√2−√3, d₊=√2+√3 and
Pr(D=d₊)=−d₋/(d₊−d₋). After dividing by √2, the remaining uniform
variable on [−√3,√3] has half width √6/2. -/
theorem twoPoint_parameters :
    let s := Real.sqrt 2
    let t := Real.sqrt 3
    let c := Real.sqrt 6
    (-(s-t) / ((s+t)-(s-t)) = (c-2)/(2*c)) ∧
      (s-t)/s = 1-c/2 ∧ (s+t)/s = 1+c/2 ∧ t/s = c/2 := by
  dsimp
  let s := Real.sqrt 2
  let t := Real.sqrt 3
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have ht0 : t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hc : Real.sqrt 6 = s*t := by
    dsimp [s,t]
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [hc, ← (show s = Real.sqrt 2 from rfl), ← (show t = Real.sqrt 3 from rfl)]
  rw [show s+t-(s-t) = 2*t by ring]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (field_simp [hs0,ht0]; ring_nf; simp [hs,ht]) <;> ring

/-- Write the uniform noise as √3 times a uniform variable on [−1,1].
The affine transformations of its two possible shifts give the two
pieces of runTwoExpectation by the interval-integral change of variables. -/
theorem twoPoint_uniform_mixture (f : ℝ → ℝ) :
    let c := Real.sqrt 6
    ((c+2)/(2*c))/2 * (∫ x in (-1:ℝ)..1, f (c/2*x + (1-c/2))) +
    ((c-2)/(2*c))/2 * (∫ x in (-1:ℝ)..1, f (c/2*x + (1+c/2))) =
    runTwoExpectation f := by
  let c := Real.sqrt 6
  have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  let L := ∫ x in (1-c)..1, f x
  let R := ∫ x in (1:ℝ)..(1+c), f x
  change ((c+2)/(2*c))/2 * _ + ((c-2)/(2*c))/2 * _ =
    (c+2)/(2*c^2)*L + (c-2)/(2*c^2)*R
  rw [intervalIntegral.integral_comp_mul_add f (div_ne_zero hc two_ne_zero),
    intervalIntegral.integral_comp_mul_add f (div_ne_zero hc two_ne_zero)]
  rw [show c/2*(-1)+(1-c/2) = 1-c by ring,
    show c/2*1+(1-c/2) = 1 by ring,
    show c/2*(-1)+(1+c/2) = 1 by ring,
    show c/2*1+(1+c/2) = 1+c by ring]
  change ((c+2)/(2*c))/2 * ((c/2)⁻¹ * L) +
    ((c-2)/(2*c))/2 * ((c/2)⁻¹ * R) =
      (c+2)/(2*c^2)*L + (c-2)/(2*c^2)*R
  field_simp [hc]
  ring


theorem runTwoMoments :
    runTwoExpectation (fun _ => 1) = 1 ∧
    runTwoExpectation (fun z => z ^ (1 : ℕ)) = 0 ∧
    runTwoExpectation (fun z => z ^ (2 : ℕ)) = 1 ∧
    runTwoExpectation (fun z => z ^ (3 : ℕ)) = 1 ∧
    runTwoExpectation (fun z => z ^ (4 : ℕ)) = 21/5 ∧
    runTwoExpectation (fun z => z ^ (6 : ℕ)) = 223/7 := by
  let c : ℝ := Real.sqrt 6
  have h2 : c^2 = 6 := Real.sq_sqrt (by norm_num)
  have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hrec (k : ℕ) : c^(k+2) = c^k * 6 := by rw [pow_add, h2]
  have h3 : c^3 = c*6 := by simpa using hrec 1
  have h4 : c^4 = 36 := by have h := hrec 2; rw [h2] at h; nlinarith
  have h5 : c^5 = c*36 := by have h := hrec 3; rw [h3] at h; nlinarith
  have h6 : c^6 = 216 := by have h := hrec 4; rw [h4] at h; nlinarith
  have h7 : c^7 = c*216 := by have h := hrec 5; rw [h5] at h; nlinarith
  have h8 : c^8 = 1296 := by have h := hrec 6; rw [h6] at h; nlinarith
  change runTwoExpectation (fun z => z^(0:ℕ)) = 1 ∧ _
  unfold runTwoExpectation
  change ((c + 2) / (2*c^2) * (∫ z in (1-c)..1, z ^ 0) +
           (c - 2) / (2*c^2) * (∫ z in (1:ℝ)..(1+c), z ^ 0) = 1) ∧ _
  simp only [integral_pow]
  rw [← (show c = Real.sqrt 6 from rfl)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (norm_num [h2]; ring_nf) <;> simp [h2,h3,h4,h5,h6,h7,h8] <;> ring

/-- Unnormalized real beta density and its normalizing integral. -/
noncomputable def betaKernel (s t x : ℝ) : ℝ := x ^ (s - 1) * (1 - x) ^ (t - 1)
noncomputable def betaMass (s t : ℝ) : ℝ := ∫ x in (0:ℝ)..1, betaKernel s t x

private theorem ofReal_betaMass (s t : ℝ) :
    (betaMass s t : ℂ) = Complex.betaIntegral s t := by
  unfold betaMass Complex.betaIntegral
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
  simp only [betaKernel, Complex.ofReal_mul, Complex.ofReal_cpow hx.1,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2), Complex.ofReal_sub, Complex.ofReal_one]

theorem betaMass_gamma {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    betaMass s t = Real.Gamma s * Real.Gamma t / Real.Gamma (s+t) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (s:ℂ)) (t := (t:ℂ)) hs ht
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← ofReal_betaMass, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
  have hr := Complex.ofReal_injective h
  apply (eq_div_iff (Real.Gamma_pos_of_pos (add_pos hs ht)).ne').mpr
  linarith [mul_comm (Real.Gamma (s+t)) (betaMass s t)]

private theorem betaMass_succ {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    betaMass (s+1) t = s/(s+t) * betaMass s t := by
  rw [betaMass_gamma (by linarith) ht, betaMass_gamma hs ht,
    show s+1+t = (s+t)+1 by ring, Real.Gamma_add_one hs.ne',
    Real.Gamma_add_one (add_pos hs ht).ne']
  field_simp [(add_pos hs ht).ne', (Real.Gamma_pos_of_pos (add_pos hs ht)).ne']
  ring

/-- Normalized raw beta moments, before the affine transformation W = 4U−1. -/
noncomputable def betaRaw (k : ℕ) : ℝ := betaMass (1/2+k) (3/2) / betaMass (1/2) (3/2)

theorem betaRaw_zero : betaRaw 0 = 1 := by
  have h : 0 < betaMass (1/2) (3/2) := by
    rw [betaMass_gamma (by norm_num) (by norm_num)]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.Gamma_pos_of_pos (by norm_num))
  simpa only [betaRaw, Nat.cast_zero, add_zero] using div_self h.ne'

theorem betaRaw_succ (k : ℕ) :
    betaRaw (k+1) = ((k:ℝ)+1/2)/(k+2) * betaRaw k := by
  unfold betaRaw
  push_cast
  rw [show (1/2:ℝ) + (k+1) = (1/2+k)+1 by ring,
    betaMass_succ (by positivity) (by norm_num)]
  ring_nf

/-- Exact expectations for the first multiplier, represented by the
normalized real beta density on [0,1] and the transformation x ↦ 4x−1. -/
noncomputable def runOneExpectation (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, f (4*x-1) * betaKernel (1/2) (3/2) x) / betaMass (1/2) (3/2)

private theorem betaRaw_integrand (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x^k * betaKernel (1/2) (3/2) x = betaKernel (1/2+k) (3/2) x := by
  unfold betaKernel
  rw [← mul_assoc, ← Real.rpow_natCast x k,
    show (1/2:ℝ) + k - 1 = (k:ℝ) + (1/2-1) by ring,
    Real.rpow_add' hx]
  intro he
  by_cases hk : k = 0
  · subst k; norm_num at he
  · have h : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    linarith

theorem betaMonomial_integrable (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => x^k * betaKernel (1/2) (3/2) x) volume 0 1 := by
  have h₀ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := (1/2:ℝ)-1) (by norm_num)
  have h₁ : Continuous (fun x : ℝ => (1-x) ^ ((3/2:ℝ)-1)) :=
    (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by norm_num))
  have h₂ := h₀.mul_continuousOn h₁.continuousOn
  exact h₂.continuousOn_mul ((continuous_id.pow k).continuousOn)

private theorem betaNormalizedMonomial (k : ℕ) :
    (∫ x in (0:ℝ)..1, x^k * betaKernel (1/2) (3/2) x) /
      betaMass (1/2) (3/2) = betaRaw k := by
  unfold betaRaw betaMass
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
  exact betaRaw_integrand k x hx.1


/-- The binomial transformation of the actual beta integral. The coefficients
are integrated term by term on [0,1] after proving integrability at zero. -/
theorem runOneMoment_formula (k : ℕ) :
    runOneExpectation (fun z => z^k) =
      ∑ j ∈ Finset.range (k+1),
        (4^j * (-1:ℝ)^(k-j) * (k.choose j:ℝ)) * betaRaw j := by
  let c := fun j : ℕ => 4^j * (-1:ℝ)^(k-j) * (k.choose j:ℝ)
  let w := betaKernel (1/2) (3/2)
  have mul_id (x : ℝ) :
      (4*x-1)^k * w x = ∑ j ∈ Finset.range (k+1), c j * (x^j * w x) := by
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [c]
    rw [mul_pow]
    ring
  have hint (i : ℕ) : IntervalIntegrable (fun x => c i * (x^i * w x)) volume 0 1 :=
    (betaMonomial_integrable i).const_mul _
  unfold runOneExpectation
  change (∫ x in (0:ℝ)..1, (4*x-1)^k * w x) / _ = _
  simp_rw [mul_id]
  rw [intervalIntegral.integral_finset_sum (fun j _ => hint j), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]
  exact congrArg (c j * ·) (betaNormalizedMonomial j)

theorem runOneMoments :
    runOneExpectation (fun _ => 1) = 1 ∧
    runOneExpectation (fun z => z ^ (1 : ℕ)) = 0 ∧
    runOneExpectation (fun z => z ^ (2 : ℕ)) = 1 ∧
    runOneExpectation (fun z => z ^ (3 : ℕ)) = 1 ∧
    runOneExpectation (fun z => z ^ (4 : ℕ)) = 3 ∧
    runOneExpectation (fun z => z ^ (6 : ℕ)) = 15 := by
  change runOneExpectation (fun z => z^(0:ℕ)) = 1 ∧ _
  simp only [runOneMoment_formula]
  norm_num [Finset.sum_range_succ, Nat.choose, betaRaw_succ, betaRaw_zero]

/-- At the two actual multiplier laws, the affine combination matches the target
fourth moment and its sixth moment differs by the exact coefficient in the
one-exceptional-row lower bound. -/
theorem extrapolated_moments :
    (8*runOneExpectation (fun z => z^(4:ℕ)) -
      5*runTwoExpectation (fun z => z^(4:ℕ)))/3 = 1 ∧
    (8*runOneExpectation (fun z => z^(6:ℕ)) -
      5*runTwoExpectation (fun z => z^(6:ℕ)))/3 = -275/21 := by
  obtain ⟨_, _, _, _, h14, h16⟩ := runOneMoments
  obtain ⟨_, _, _, _, h24, h26⟩ := runTwoMoments
  norm_num [h14, h16, h24, h26]

end SelfNormalized.WildWeights
end
