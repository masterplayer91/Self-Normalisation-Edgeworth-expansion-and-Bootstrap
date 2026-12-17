import LowHighJitter
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.PolynomialJitter
open PolynomialBandShift EmpiricalFrequency
variable {p k d:ℕ}

def rowJitter (μ ν:Measure (V p))(σ:ℝ):Measure (V p) :=
  (μ.prod ν).map (fun yz:V p×V p=>yz.1+σ • yz.2)

instance rowJitter_probability (μ ν:Measure (V p))[IsProbabilityMeasure μ][IsProbabilityMeasure ν](σ:ℝ):
    IsProbabilityMeasure (rowJitter μ ν σ):=
  isProbabilityMeasure_map (show Measurable (fun yz:V p×V p=>yz.1+σ • yz.2) by fun_prop).aemeasurable

private theorem cf_jitter (F:Frame p k d)(μ ν:Measure (V p))[IsProbabilityMeasure μ][IsProbabilityMeasure ν](σ:ℝ)(t:V k):
    cf F (rowJitter μ ν σ) t=(∫y,∫z,ph F t (y+σ • z) ∂ν ∂μ) ∧
    cf F (rowJitter μ ν σ) t=(∫z,∫y,ph F t (y+σ • z) ∂μ ∂ν):=by
  let f:=fun yz:V p×V p=>ph F t (yz.1+σ • yz.2)
  have mm:Measurable (fun yz:V p×V p=>yz.1+σ • yz.2):=by fun_prop
  have cm:Measurable (ph F t):=(cont_phase ..).measurable
  have int:Integrable f (μ.prod ν):=by
    apply (integrable_const (μ:=μ.prod ν) (1:ℝ)).mono' (cm.comp mm).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun yz=>(phase_unit F t _).le)
  unfold cf rowJitter
  rw [integral_map mm.aemeasurable cm.aestronglyMeasurable]
  exact ⟨integral_prod f int,integral_prod_symm f int⟩

/-- On a bounded component, a finite empirical Fourier band is sufficient to
create a true exterior polynomial Cramér gap by adding tiny independent
bounded row noise with an exterior gap. The original coordinates are perturbed
before taking powers; no inconsistent noise is introduced in the lifted space. -/
theorem jitter_exterior (F:Frame p k d)(D:ℝ):∃C:ℝ,1≤C ∧
    ∀(μ ν:Measure (V p))[IsProbabilityMeasure μ][IsProbabilityMeasure ν],
      (∀ᵐ y ∂μ,‖y‖≤D) → (∀ᵐ z ∂ν,‖z‖≤D) →
      ∀ {σ b b₀ ρ ρ₀:ℝ},0<σ → σ≤1 → 0≤b → 0≤b₀ →
      (∀t:V k,b≤‖t‖ → ‖t‖≤ C^2*b₀/σ^d → ‖cf F μ t‖≤ρ) →
      (∀t:V k,b₀≤‖t‖ → ‖cf F ν t‖≤ρ₀) →
      ∀t:V k,C*b≤‖t‖ → ‖cf F (rowJitter μ ν σ) t‖≤max ρ ρ₀:=by
  obtain ⟨C,C1,dist⟩:=bounded_distortion F D
  have cp:0<C:=by linarith
  refine ⟨C,C1,?_⟩
  intro μ ν _ _ boundY boundZ σ b b₀ ρ ρ₀ sp su bn b₀n finite high t outside
  have pd:0<σ^d:=pow_pos sp _
  by_cases low:‖t‖≤C*b₀/σ^d
  · rw [(cf_jitter F μ ν σ t).2]
    apply le_trans _ (le_max_left ..)
    apply (show (∀ᵐz ∂ν,‖∫y,ph F t (y+σ • z) ∂μ‖≤ρ) → _ from fun hh=>by simpa using norm_integral_le_of_norm_le_const hh)
    filter_upwards [boundZ] with z sz
    have sz':‖σ • z‖≤D:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos sp];exact (mul_le_of_le_one_left (norm_nonneg _) su).trans sz
    obtain ⟨upper,lower⟩:=dist (σ • z) sz' t
    rw [cf_trans]
    apply finite
    · exact (le_of_mul_le_mul_left (outside.trans lower) cp)
    · apply upper.trans
      calc C*‖t‖≤C*(C*b₀/σ^d):=mul_le_mul_of_nonneg_left low cp.le
           _=_:=by ring
  · rw [(cf_jitter F μ ν σ t).1]
    apply le_trans _ (le_max_right ..)
    apply (show (∀ᵐy ∂μ,‖∫z,ph F t (y+σ • z) ∂ν‖≤ρ₀) → _ from fun hh=>by simpa using norm_integral_le_of_norm_le_const hh)
    filter_upwards [boundY] with y hy
    rw [cf_dilate_trans]
    apply high
    apply le_trans _ (dilate_lower F _ sp su)
    have tr: C*b₀<‖t‖*σ^d:=(div_lt_iff₀ pd).mp (lt_of_not_ge low)
    obtain ⟨_,inv⟩:=dist y hy t
    have rr:=mul_le_mul_of_nonneg_right inv pd.le
    apply le_of_mul_le_mul_left _ cp
    calc C*b₀≤‖t‖*σ^d:=tr.le
         _≤_:=rr
         _=_:=by ring

end SelfNormalized.PolynomialJitter
#print axioms SelfNormalized.PolynomialJitter.jitter_exterior
