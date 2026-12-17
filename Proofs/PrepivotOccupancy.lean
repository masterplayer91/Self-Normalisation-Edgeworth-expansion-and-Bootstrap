import PrepivotRetention

/-! In the polynomial example, the joint probability that the first
resampling retains every marked row tends to zero. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint EmpiricalProbability Occupancy
variable {n p : ℕ}

def marked (z : Latent n p) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ j, z.1 j i ≠ 0

abbrev original (n : ℕ) := sampleLaw n (size n)
abbrev joint (n : ℕ) := (original n).prod (resamplingLaw n)
abbrev recordSpace (n : ℕ) := Latent n (size n)

theorem sample_prob (h0 : 0 ≤ RareColumns.cellRate n) (h1 : RareColumns.cellRate n ≤ 1) :
    IsProbabilityMeasure (sampleLaw n p) := by
  letI := RareColumns.markLaw_probability h0 h1
  letI : IsProbabilityMeasure (gauss n p) := ⟨by
    simp only [gauss,gaussianColumn,Measure.pi_univ,measure_univ,Finset.prod_const_one]⟩
  letI : IsProbabilityMeasure (RareColumns.array (RareColumns.cellRate n) n p) := ⟨by
    simp only [RareColumns.array,RareColumns.col,Measure.pi_univ,measure_univ,Finset.prod_const_one]⟩
  exact Measure.prod.instIsProbabilityMeasure _ _

theorem eventually_prob : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (original n) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,hlog.eventually_ge_atTop 1] with n hn hx
  obtain ⟨h₀,h₁,-⟩ := RareColumns.rate_constraints (by exact_mod_cast hn) hx
  exact sample_prob h₀ h₁

theorem draws_prob (n : ℕ) : IsProbabilityMeasure (resamplingLaw n) := by
  unfold resamplingLaw
  infer_instance

theorem finite_hits (hn : 2 ≤ (n:ℝ)) (hl : 1 ≤ Real.log n) :
    let p := RareColumns.dim n
    ((sampleLaw n p).prod (resamplingLaw n)).real {w | hits (marked w.1) w.2} ≤
    avg (fun r : Draw n => if omissionFraction r ≤ Real.exp (-1)/2 then 1 else 0) +
      Real.exp (-(Real.exp (-1)/2/4 * Real.sqrt (Real.log n))) := by
  intro p
  obtain ⟨h0,h1,-⟩ := RareColumns.rate_constraints hn hl
  letI := RareColumns.markLaw_probability h0 h1
  letI := draws_prob n
  letI := sample_prob (p:=p) h0 h1
  letI : IsProbabilityMeasure (gauss n p) := ⟨by
    simp only [gauss,gaussianColumn,Measure.pi_univ,measure_univ,Finset.prod_const_one]⟩
  let B := {w : Latent n p × Pick n | hits (marked w.1) w.2}
  have meas : MeasurableSet B := by
    let A := {w : Marks n p × Pick n | hits
      (Finset.univ.filter (fun i => ∃ j, w.1 j i ≠ 0)) w.2}
    exact (show Measurable fun w : Latent n p × Pick n => (w.1.1,w.2) by fun_prop)
      (Set.toFinite A).measurableSet
  let c := Real.exp (-1)/2
  let b := Real.exp (-(c/4 * Real.sqrt (Real.log n)))
  let q (r : Pick n) := if omissionFraction r ≤ c then (1:ℝ) else 0
  have hn0 : 0 < (n:ℝ) := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  have bound (r : Pick n) :
      (sampleLaw n p).real ((fun z => (z,r)) ⁻¹' B) ≤ q r + b := by
    by_cases ho : omissionFraction r ≤ c
    · have hq : q r = 1 := if_pos ho
      rw [hq]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hq : q r = 0 := if_neg ho
    rw [hq,zero_add]
    let O := Finset.univ.filter (fun i => ∀ k, r k ≠ i)
    have hj : c * (n:ℝ) ≤ O.card := by
      rw [omissionFraction_eq_card] at ho
      exact (le_div_iff₀ hn0).mp (le_of_lt (lt_of_not_ge ho))
    have sub : (fun z => (z,r)) ⁻¹' B ⊆
        (RareColumns.noUseful p O) ×ˢ (Set.univ : Set (NormalData n p)) := by
      intro z hz
      refine ⟨mem_univ_pi.mpr (fun j h => ?_),mem_univ _⟩
      obtain ⟨i,h⟩ := mem_iUnion.mp h
      obtain ⟨hi,hm⟩ := mem_iUnion.mp h
      have one : z.1 j i = 1 := by simpa using mem_univ_pi.mp hm i
      obtain ⟨k,hk⟩ := hz i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,by rw [one]; decide⟩)
      exact (Finset.mem_filter.mp hi).2 k hk
    refine (measureReal_mono sub).trans ?_
    simp only [sampleLaw,measureReal_def,Measure.prod_prod,measure_univ,mul_one]
    exact RareColumns.isolation_bound hn hl (by unfold c; positivity) O hj
  have eq : ((sampleLaw n p).prod (resamplingLaw n)).real B =
      ∫ r, (sampleLaw n p).real ((fun z => (z,r)) ⁻¹' B) ∂resamplingLaw n := by
    simp only [measureReal_def]
    rw [Measure.prod_apply_symm meas]
    exact (integral_toReal (measurable_measure_prodMk_right meas).aemeasurable
      (ae_of_all _ (fun _ => measure_lt_top _ _))).symm
  rw [eq,integral_resampling_eq_avg]
  apply (avg_mono bound).trans
  rw [avg_add,avg_const hnN]

theorem hits_vanish : Tendsto (fun n => joint n {w | hits (marked w.1) w.2})
    atTop (𝓝 0) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hg
  have hIso := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hroot.const_mul_atTop (show 0 < Real.exp (-1)/2/4 by positivity))
  have bd := (ENNReal.continuous_ofReal.tendsto _).comp (omission_fraction_lower.add hIso)
  rw [zero_add,ENNReal.ofReal_zero] at bd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (0:ℝ≥0∞))
    tendsto_const_nhds bd (Eventually.of_forall (fun _ => zero_le _))
  filter_upwards [eventually_ge_atTop 2,hg.eventually_ge_atTop 1] with n hn hl
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hlog : 0 < Real.log n := by change 1 ≤ Real.log n at hl; linarith
  have hdim : 0 < RareColumns.dim n := Nat.ceil_pos.mpr (mul_pos hn0 (pow_pos hlog _))
  have hsize : size n = RareColumns.dim n := max_eq_right hdim
  let P (d : ℕ) := ((sampleLaw n d).prod (resamplingLaw n)) {w | hits (marked w.1) w.2}
  change P (size n) ≤ _
  rw [hsize]
  obtain ⟨h0,h1,-⟩ := RareColumns.rate_constraints hnR hl
  letI := sample_prob (p:=RareColumns.dim n) h0 h1
  letI := draws_prob n
  unfold P
  rw [←ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (finite_hits hnR hl)

end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.hits_vanish
