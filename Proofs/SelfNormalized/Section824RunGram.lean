import SelfNormalized.Section824RunLaws
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

open Filter SelfNormalized.EmpiricalGram
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {ρ b B : ℝ}

/-- A simultaneous finite cutoff can discard arbitrarily little mass
for any real measurable height. No moments are required. -/
theorem bounded_mass (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (ym : Measurable Y) {ε : ℝ} (ep : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ μ.real {x | B < Y x} ≤ ε := by
  let S := fun k : ℕ => {x | (k:ℝ) < Y x}
  have sm (k) : MeasurableSet (S k) := measurableSet_lt measurable_const ym
  have anti : Antitone S := by
    intro i j ij x hx
    exact lt_of_le_of_lt (by exact_mod_cast ij : (i:ℝ) ≤ j) hx
  have empty : ⋂ k, S k = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨k,hk⟩ := exists_nat_gt (Y x)
    exact not_lt.mpr hk.le (mem_iInter.mp hx k)
  have h := tendsto_measure_iInter_atTop (μ:=μ) (fun k => (sm k).nullMeasurableSet)
    anti ⟨0,measure_ne_top _ _⟩
  rw [empty,measure_empty] at h
  have hz := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h)
  rw [ENNReal.toReal_zero] at hz
  obtain ⟨k,hk,large⟩ := ((hz.eventually (gt_mem_nhds ep)).and (eventually_gt_atTop 0)).exists
  exact ⟨k, by exact_mod_cast large, le_of_lt hk⟩

/-- A Fourier gap forces nonzero energy even if a fixed small exceptional
set is discarded. Outside that set the original phase is u times g. -/
theorem energy_of_gap (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ) (fm : Measurable f) (ig : Integrable (fun x => g x^2) μ)
    (S : Set Ω) (ms : MeasurableSet S) (small : μ.real Sᶜ ≤ (1-ρ)/4)
    (u : ℝ) (eq : ∀ x ∈ S, f x = u * g x)
    (gap : ‖phi μ f‖ ≤ ρ) :
    1-ρ ≤ u^2 * ∫ x, g x^2 ∂μ := by
  have ie : Integrable (fun x => Complex.exp ((f x:ℂ)*Complex.I)) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have re : (phi μ f).re = ∫ x, cos (f x) ∂μ := by
    simpa only [phi, RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] using (integral_re ie).symm
  have low := (Complex.re_le_norm _).trans gap
  rw [re] at low
  have ic : Integrable (fun x => cos (f x)) μ :=
    (integrable_const (μ:=μ) (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => abs_cos_le_one (f x))
  let E := Sᶜ.indicator (fun _ => (2:ℝ))
  have iE : Integrable E μ := (integrable_const _).indicator ms.compl
  have pt (x : Ω) : 1 - cos (f x) ≤ (u^2/2)*g x^2 + E x := by
    by_cases hx : x ∈ S
    · rw [eq x hx, show E x = 0 from indicator_of_not_mem (show x ∉ Sᶜ from fun h => h hx) _]
      linarith only [Real.one_sub_sq_div_two_le_cos (x:=u*g x)]
    · rw [show E x = 2 from indicator_of_mem hx _]
      linarith only [Real.neg_one_le_cos (f x), show 0 ≤ (u^2/2)*g x^2 by positivity]
  have bound : (∫ x, 1 - cos (f x) ∂μ) ≤ ∫ x, (u^2/2)*g x^2 + E x ∂μ :=
    integral_mono ((integrable_const (1:ℝ)).sub ic) ((ig.const_mul _).add iE) pt
  rw [integral_sub (integrable_const _) ic, integral_add (ig.const_mul _) iE, integral_const,
    measureReal_univ_eq_one, one_smul, integral_const_mul] at bound
  have paid : (∫ x,E x ∂μ) = μ.real Sᶜ * 2 := by
    unfold E
    rw [integral_indicator_const _ ms.compl, smul_eq_mul]
  linarith only [paid,bound,small,low]

/-- The second moment of a bounded linear combination is its Gram form. -/
theorem bounded_gram_form (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Fin d → Ω → ℝ)
    (fm : ∀ i, Measurable (f i)) (fb : ∀ i x, |f i x| ≤ 1) (z : Fin d → ℝ) :
    Integrable (fun x => (∑ i, z i*f i x)^2) μ ∧
    (∫ x, (∑ i, z i*f i x)^2 ∂μ) = form (gram μ f) z := by
  have pair (i j) : Integrable (fun x => f i x*f j x) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' ((fm i).mul (fm j)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (fb i x) (fb j x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have eq (x) : (∑ i, z i*f i x)^2 = ∑ i, ∑ j, z i*z j*(f i x*f j x) := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have term (i j) := (pair i j).const_mul (z i*z j)
  have row (i) := integrable_finset_sum Finset.univ (fun j _ => term i j)
  simp_rw [eq]
  refine ⟨integrable_finset_sum _ (fun i _ => row i), ?_⟩
  rw [integral_finset_sum _ (fun i _ => row i)]
  simp_rw [integral_finset_sum _ (fun j _ => term _ j), integral_const_mul]
  rfl

end SelfNormalized.TwoRunBounds
end
