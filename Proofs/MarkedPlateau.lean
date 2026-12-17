import Self_Normalized_Bootstrap

section
open MeasureTheory Real Set
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CapFourier

/-- The unnormalized real square source on the entire sample, after projection. -/
def markedSample {n p : ℕ} (J : Finset (Fin p)) (τ : ℝ) (u v : Fin p → ℝ)
    (x : Fin n → Vec p) : ℝ := ∑ i, cutPhase J τ u v (x i)

private theorem markedSample_meas {n p : ℕ} (J : Finset (Fin p)) (τ : ℝ)
    (u v : Fin p → ℝ) : Measurable (@markedSample n p J τ u v) :=
  Finset.measurable_sum _ (fun i _ => (cutPhase_measurable ..).comp (measurable_pi_apply i))

private theorem rowSquaresContract {p m : ℕ} (J : Finset (Fin p)) (τ : ℝ)
    (u v : Fin p → ℝ) (D : Fin m → Fin p → ℝ) (s : Fin m → ℝ) (x : Vec p) :
    cutPhase J τ u v x + ∑ d, s d * cutPhase J τ 0 (D d) x =
      cutPhase J τ u (fun j => v j + ∑ d, s d * D d j) x := by
  simp only [cutPhase, Pi.zero_apply, zero_mul, zero_add, Finset.mul_sum, add_mul,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, add_assoc]

private theorem sampleSquaresContract {n p m : ℕ} (J : Finset (Fin p)) (τ : ℝ)
    (u v : Fin p → ℝ) (D : Fin m → Fin p → ℝ) (s : Fin m → ℝ) (x : Fin n → Vec p) :
    markedSample J τ u v x + ∑ d, s d * markedSample J τ 0 (D d) x =
      markedSample J τ u (fun j => v j + ∑ d, s d * D d j) x := by
  simp only [markedSample, Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin m)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => rowSquaresContract J τ u v D s (x i))

/-- The joint characteristic-function gap on the original row implies a nonlinear
exterior contour bound on the actual square-root-capped statistic, simultaneously for
any finite collection of contracted square marks, with an explicit multiplier norm. -/
theorem capped_population_plateau {p n k m : ℕ} (P : RowLaw p)
    (J : Finset (Fin p)) (hJ : J.Nonempty) (hk : J.card ≤ k)
    {q M τ b ρ₀ ρ : ℝ} (hm : momentBound P q M) (hq : 2 ≤ q) (ht : 0 < τ)
    (hb : 0 < b) (hρ₀ : 0 ≤ ρ₀) (hρ : ρ < 1) (hC : projectedGap P k b ρ₀)
    (a c u v : Fin p → ℝ) (D : Fin m → Fin p → ℝ) (θ : Fin m → ℂ)
    {r d K : ℝ} (hr : 0 ≤ r) (freq : r^2 ≤ ∑ j ∈ J, (u j)^2)
    (budget : ρ₀ + 2*exp (2*exponentBound J τ a c)*firstMomentBound J M a c +
      2*(J.card*(M/τ^q)) ≤ ρ)
    (χ χ' χ'' : ℝ → ℝ) (c1 : ∀ y, HasDerivAt χ (χ' y) y)
    (c2 : ∀ y, HasDerivAt χ' (χ'' y) y) (c3 : Continuous χ'')
    (hd : 0 < d) (dh : d ≤ 1/4) (hK : 0 ≤ K)
    (sz : ∀ y, |χ y| ≤ K ∧ |χ' y| ≤ K ∧ |χ'' y| ≤ K)
    (off : ∀ y, y ∉ Set.Icc (-2:ℝ) 2 → χ y = 0 ∧ χ' y = 0 ∧ χ'' y = 0) :
    let μ := (P : Measure (Vec p))
    let W := likelihood μ (cutPhase J τ a c)
    let ν := Measure.pi (fun _ : Fin n => μ.withDensity (fun x => ENNReal.ofReal (W x)))
    let V j := @markedSample n p J τ 0 (D j)
    let Q := 10*K*d^2
    let L (j : Fin m) := exp (|(θ j).re| *Q)
    let U (j : Fin m) := ‖θ j‖*Q
    ‖∫ x, Complex.exp ((markedSample J τ u v x : ℂ)*Complex.I) *
       ∏ j, Complex.exp (θ j * ((χ (V j x/d)*root0 (V j x) : ℝ):ℂ)) ∂ν‖ ≤
      exp (-(n:ℝ)*((1-ρ^2)/8)*min 1 (r^2/b^2)) *
        ∏ j, (1+4*π*(L j+1+L j*((U j)^2+U j))) := by
  intro μ W ν V Q L U
  have eb : 0 ≤ exponentBound J τ a c :=
    Finset.sum_nonneg (fun j _ => add_nonneg (mul_nonneg (abs_nonneg _) ht.le)
      (mul_nonneg (abs_nonneg _) (by positivity)))
  obtain ⟨_, _, _, ip, _⟩ := normalized_tilt μ (cutPhase J τ a c) (cutPhase_measurable ..)
    _ eb (cutPhase_bounded J ht.le a c)
  letI : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (W x))) := ip
  letI : IsProbabilityMeasure ν := by exact @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ _ (fun _ => ip)
  let F := fun x : Fin n → Vec p => Complex.exp ((markedSample J τ u v x:ℂ)*Complex.I)
  have mF : Measurable F := by
    dsimp only [F]; exact Complex.measurable_exp.comp
      ((Complex.continuous_ofReal.measurable.comp (markedSample_meas ..)).mul_const _)
  have iF : Integrable F ν := (integrable_const (μ:=ν) (1:ℝ)).mono' mF.aestronglyMeasurable
    (ae_of_all _ (fun x => (Complex.norm_exp_ofReal_mul_I _).le))
  apply capped_square_root_gap ν F mF iF V (fun j => markedSample_meas ..) θ χ χ' χ''
    c1 c2 c3 hd dh hK sz off (Real.exp_pos _).le
  intro η
  by_cases zr : r=0
  · have rz : r=0 := zr
    rw [rz]; simp only [zero_pow (by decide : 2 ≠ 0),zero_div,min_eq_right zero_le_one,
      mul_zero, Real.exp_zero]
    have major (x : Fin n → Vec p) : ‖F x * ∏ i, phase (η i) (V i x)‖ ≤ 1 := by
      simp only [F,phase,norm_mul,norm_prod,Complex.norm_exp_ofReal_mul_I,Finset.prod_const_one,mul_one,le_refl]
    have h := norm_integral_le_of_norm_le (integrable_const (μ:=ν) (1:ℝ)) (ae_of_all _ major)
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using h
  let s := fun j => 2*π*η j
  let v' := fun j => v j + ∑ d, s d * D d j
  have fr : r^2 ≤ ∑ j ∈ J, ((u j)^2+(v' j)^2) :=
    freq.trans (Finset.sum_le_sum (fun j _ => le_add_of_nonneg_right (sq_nonneg _)))
  have bound := truncated_tilted_projection (n:=n) P J hJ hk hm hq ht hb hρ₀ hρ hC
    a c u v' r (lt_of_le_of_ne hr (Ne.symm zr)) fr budget
  convert bound using 2
  change (∫ x, F x * ∏ j, phase (η j) (V j x) ∂ν) =
    ∫ x, Complex.exp ((markedSample J τ u v' x:ℂ)*Complex.I) ∂ν
  apply integral_congr_ae; apply ae_of_all
  intro x
  simp only [F, phase, ← Complex.exp_sum, ← Complex.exp_add, ← Finset.sum_mul,
    ← add_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add]
  exact congrArg (fun z:ℝ => Complex.exp ((z:ℂ)*Complex.I)) (sampleSquaresContract J τ u v D s x)

end SelfNormalized.CutProjection
end
end
