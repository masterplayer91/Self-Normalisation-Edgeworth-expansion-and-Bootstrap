import SelfNormalized.Section826WeightFamily
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open scoped ContDiff

/-- Pointwise conditions for profiles localized to a common compact set
in the scatter variables. In particular no L¹ estimates are assumed. -/
def LocalBand (m k n : ℕ) (H : ℝ) (K : Set (degreeSlots p 2 → ℝ))
    (f : RankPlane p → ℂ) : Prop :=
  Measurable f ∧ ∀ s : degreeSlots p 1 → ℝ, ‖s‖ ≤ (n:ℝ)^m →
    let u := fun x => f (s,x)
    ContDiff ℝ (scatterOrder p : ℕ∞) u ∧
    (∀ x, x ∉ K → u x = 0) ∧
    ∀ x ∈ K, ‖u x‖ ≤ H * (1+‖s‖)^k ∧
      ‖iteratedFDeriv ℝ (scatterOrder p) u x‖ ≤ H * (1+‖s‖)^k

theorem localBand_smooth {K : Set (degreeSlots p 2 → ℝ)} (kc : IsCompact K)
    {f : RankPlane p → ℂ} (hf : LocalBand m k n H K f) :
    SmoothBand m k n (volume.real K * H) f := by
  refine smoothBand_of_compact hf.1 ?_
  intro s hs
  let u := fun x => f (s,x)
  obtain ⟨diff,zero,bd⟩ := hf.2 s hs
  have sub : tsupport u ⊆ K := by
    apply closure_minimal _ kc.isClosed
    exact fun x hx => Classical.byContradiction fun no => hx (zero x no)
  have comp : HasCompactSupport u := kc.of_isClosed_subset isClosed_closure sub
  have dsub : Function.support (iteratedFDeriv ℝ (scatterOrder p) u) ⊆ K :=
    (support_iteratedFDeriv_subset _).trans sub
  let L := H * (1+‖s‖)^k
  have it : Integrable (K.indicator (fun _ => L)) volume :=
    (integrable_indicator_iff kc.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr kc.measure_lt_top))
  have eq : (∫ x, K.indicator (fun _ => L) x) = volume.real K * H * (1+‖s‖)^k := by
    rw [integral_indicator kc.measurableSet, setIntegral_const, smul_eq_mul, mul_assoc]
  refine ⟨diff,comp,?_,?_⟩
  · refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) it ?_).trans_eq eq
    filter_upwards with x
    by_cases mem : x ∈ K
    · rw [indicator_of_mem mem]
      exact (bd x mem).1
    rw [indicator_of_not_mem mem, show f (s,x) = 0 from zero x mem, norm_zero]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) it ?_).trans_eq eq
  filter_upwards with x
  by_cases mem : x ∈ K
  · rw [indicator_of_mem mem]
    exact (bd x mem).2
  have z : iteratedFDeriv ℝ (scatterOrder p) u x = 0 :=
    Classical.byContradiction fun nz => mem (dsub nz)
  rw [indicator_of_not_mem mem, z, norm_zero]

/-- Fixed compact localization and a polynomial derivative bound imply
both spectral estimates for all numerator band sizes. -/
theorem spectral_of_localBand (p : ℕ) (ap : 0 < a) (hn : 0 ≤ H)
    {K : Set (degreeSlots p 2 → ℝ)} (kc : IsCompact K) (m k : ℕ) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, ∀ [NeZero n], ∀ f : RankPlane p → ℂ,
      LocalBand m k n H K f →
      spectralWeight volume a (m * firstOrder p k) n U (scatterWeight m n f) := by
  have h : 0 ≤ volume.real K * H := mul_nonneg measureReal_nonneg hn
  obtain ⟨U,up,wt⟩ := spectral_of_smoothBand p ap h m k
  exact ⟨U,up,fun n _ f hf => wt n f (localBand_smooth kc hf)⟩

#print axioms spectral_of_localBand

end SelfNormalized.TwoRunBounds
end
