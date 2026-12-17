import PrimitiveRankJump
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalTube
open Experiments Specification EmpiricalCalibration EmpiricalRankEvents EmpiricalTwoBands TrueBoundedComponent PolynomialBandShift
variable {n p:ℕ}[NeZero n][NeZero p]

theorem jump_meas (s:Target):Measurable (jump s:Rows n p→ℝ):=by
  have a:Measurable (fun x:Rows n p=>empirical x {y|maximum s y≤maximum s x}):=by
    apply finite_mass_measurable (fun x i=>maximum s (selected x i)≤maximum s x)
    exact fun i=>measurableSet_le ((maximum_measurable s).comp (selected_measurable i)) (maximum_measurable s)
  have b:Measurable (leftRank (n:=n) (p:=p) s):=by
    apply finite_mass_measurable (fun x i=>maximum s (selected x i)<maximum s x)
    exact fun i=>measurableSet_lt ((maximum_measurable s).comp (selected_measurable i)) (maximum_measurable s)
  exact a.sub b

theorem jump_unit (s:Target)(x:Rows n p):jump s x∈Icc (0:ℝ) 1:=by
  haveI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>fitted x)):=Measure.pi.instIsProbabilityMeasure _
  unfold jump;rw [rank_jump]
  constructor
  · exact ENNReal.toReal_nonneg
  · exact (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one

private theorem truncate_average {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (f:Ω→ℝ)(fm:Measurable f)(bd:∀z,f z∈Icc (0:ℝ) 1)(r:ℝ)(r0:0≤r)(E:Set Ω)(good:∀x,x∉E→f x≤r):
    (∫x,f x ∂μ)≤r+μ.real E:=by
  let S:={x:Ω|r<f x}
  have sm:MeasurableSet S:=measurableSet_lt measurable_const fm
  have sub:S⊆E:=fun x hx=>by by_contra z;exact (not_lt_of_ge (good x z)) hx
  have fi:Integrable f μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' fm.aestronglyMeasurable (Filter.Eventually.of_forall (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (bd z).1];exact (bd z).2))
  have si:Integrable (S.indicator (1:Ω→ℝ)) μ:=(integrable_const _).indicator sm
  have d:∀x,f x≤r+S.indicator (1:Ω→ℝ) x:=by
    intro x;by_cases ys:x∈S
    · rw [indicator_of_mem ys,Pi.one_apply];linarith [(bd x).2]
    · rw [indicator_of_not_mem ys,add_zero];exact le_of_not_gt ys
  have m:=integral_mono fi ((integrable_const r).add si) d
  change (∫x,f x ∂μ)≤∫x,r+S.indicator (1:Ω→ℝ) x ∂μ at m
  rw [integral_add (integrable_const r) si,integral_const,measureReal_univ_eq_one,one_smul,integral_indicator_one sm] at m
  exact m.trans (add_le_add_left (measureReal_mono sub) _)

def iterJump (s:Target)(x:Rows n p):ℝ:=∫σ:Fin n→Fin n,jump s (selected x σ) ∂EmpiricalProbability.resamplingLaw n

theorem iter_meas (s:Target):Measurable (iterJump s:Rows n p→ℝ):=by
  unfold iterJump
  simp_rw [Occupancy.integral_resampling_eq_avg]
  unfold Occupancy.avg
  apply Measurable.div _ measurable_const
  apply Finset.measurable_sum;intro i _;exact (jump_meas s).comp (selected_measurable i)

private instance :IsProbabilityMeasure (EmpiricalProbability.resamplingLaw n):=PMF.toMeasure.isProbabilityMeasure _

theorem iter_unit (s:Target)(x:Rows n p):iterJump s x∈Icc (0:ℝ) 1:=by
  constructor
  · exact integral_nonneg (fun i=>(jump_unit s (selected x i)).1)
  · let μ:=EmpiricalProbability.resamplingLaw n
    have fm:Measurable (fun σ=>jump s (selected x σ)):=measurable_of_finite _
    have fi:Integrable (fun σ=>jump s (selected x σ)) μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' fm.aestronglyMeasurable (Filter.Eventually.of_forall (fun σ=>by rw [Real.norm_eq_abs,abs_of_nonneg (jump_unit s _).1];exact (jump_unit s _).2))
    apply (integral_mono fi (integrable_const (μ:=μ) (1:ℝ)) (fun i=>(jump_unit s (selected x i)).2)).trans_eq
    simp

/-- Integrates both exceptional sets, also when only an upper outer measure
was available in the uniform Fourier good-sample construction. -/
theorem integrate_two (P:RowLaw p)(E:Set (Rows n p)){α γ r:ℝ}(r0:0≤r)(g0:0≤γ)
    (outer:(Measure.pi (fun _:Fin n=>(P:Measure (V p)))).real E≤α)
    (h:∀x:Rows n p,x∉E→(∀s:Target,jump s x≤r) ∧
       ∃E':Set (Fin n→Fin n),(EmpiricalProbability.resamplingLaw n).real E'≤γ ∧
         ∀σ,σ∉E'→∀s:Target,jump s (selected x σ)≤r)(s:Target):
    let L:=Measure.pi fun _:Fin n=>(P:Measure (V p))
    (∫x,jump s x ∂L)≤r+α ∧(∫x,iterJump s x ∂L)≤r+γ+α:=by
  intro L
  haveI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  haveI:IsProbabilityMeasure L:=Measure.pi.instIsProbabilityMeasure _
  refine ⟨(truncate_average L (jump s) (jump_meas s) (jump_unit s) r r0 E (fun x hx=>(h x hx).1 s)).trans (add_le_add_left outer _),?_⟩
  apply (truncate_average L (iterJump s) (iter_meas s) (iter_unit s) (r+γ) (add_nonneg r0 g0) E ?_).trans (add_le_add_left outer _)
  intro x hx
  obtain ⟨E',sz,good⟩:=(h x hx).2
  exact (truncate_average _ _ (measurable_of_finite _) (fun σ=>jump_unit s (selected x σ)) r r0 E' (fun σ sσ=>good σ sσ s)).trans (add_le_add_left sz _)

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.integrate_two
