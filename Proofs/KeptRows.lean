import ReservoirMasks
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalTwoBands EmpiricalFrequency PolynomialJitter
variable {p k d n:ℕ}[NeZero n]
def keptIndices (K:ℝ)(z:Rows n p):Set (Fin n):={i|‖z i‖≤K}
def keptRows (K:ℝ)(z:Rows n p)(m:V p):Measure (V p):=
  (conditional (indexLaw n) (keptIndices K z)).map (fun i=>z i+m)
instance (K:ℝ)(z:Rows n p)(m:V p):IsProbabilityMeasure (keptRows K z m):=
  isProbabilityMeasure_map (measurable_of_finite _).aemeasurable

theorem kept_mass (K:ℝ)(z:Rows n p):
    (indexLaw n).real (keptIndices K z)=1-markFrac (fun i=>flag K (z i)):=by
  have eq: (keptIndices K z)ᶜ.indicator (1:Fin n→ℝ)=(fun i=>flag K (z i)):=by
    ext i;simp [flag,keptIndices,indicator,not_le]
  rw [←index_real,←eq,integral_indicator_one (Set.toFinite _).measurableSet,measureReal_compl (Set.toFinite _).measurableSet]
  simp
theorem kept_cf (F:Frame p k d)(K:ℝ)(z:Rows n p)(m:V p)(t:V k)
    (small:markFrac (fun i=>flag K (z i))<1):
    cf F (keptRows K z m) t=kept F K z t m:=by
  let S:=keptIndices K z
  have mr:(indexLaw n).real S=1-markFrac (fun i=>flag K (z i)):=kept_mass _ _
  have nz:indexLaw n S≠0:=fun h=>by apply (sub_pos.mpr small).ne';rw [←mr];simp [measureReal_def,h]
  unfold cf keptRows
  rw [integral_map (measurable_of_finite _).aemeasurable (cont_phase ..).measurable.aestronglyMeasurable]
  change (∫i,ph F t (z i+m) ∂conditional (indexLaw n) S)=_
  unfold conditional
  rw [if_neg nz,integral_smul_measure,ENNReal.toReal_inv,←integral_indicator (Set.toFinite _).measurableSet,integral_index]
  have each: S.indicator (fun i=>ph F t (z i+m))=(fun i=>(1-(flag K (z i):ℂ))*phase F t (z i+m)):=by
    funext i;by_cases mem:i∈S
    · have b:‖z i‖≤K:=mem
      simp [mem,flag,not_lt.mpr b,Set.indicator,phase,ph]
    · have b:K<‖z i‖:=lt_of_not_ge mem
      simp [mem,flag,b,Set.indicator]
  rw [each]
  change ((indexLaw n).real S)⁻¹ • _ = _
  rw [mr,Complex.real_smul,Complex.ofReal_inv,mul_comm,←div_eq_mul_inv];rfl

theorem kept_supported (K:ℝ)(z:Rows n p)(m:V p)
    (small:markFrac (fun i=>flag K (z i))<1):∀ᵐ y ∂keptRows K z m,‖y-m‖≤K:=by
  let S:=keptIndices K z
  have nz:indexLaw n S≠0:=by
    intro v
    have h:=kept_mass K z
    change ((indexLaw n) S).toReal=_ at h
    rw [v,ENNReal.toReal_zero] at h;linarith
  apply (ae_map_iff (measurable_of_finite _).aemeasurable (measurableSet_le (measurable_id.sub measurable_const).norm measurable_const)).mpr
  change ∀ᵐ i ∂conditional (indexLaw n) S,‖z i+m-m‖≤K
  simp only [add_sub_cancel_right,conditional,if_neg nz]
  apply Measure.smul_absolutelyContinuous.ae_le
  filter_upwards [ae_restrict_mem (μ:=indexLaw n) (Set.toFinite S).measurableSet] with i hi
  exact hi

/-- A retained probability law with its actual probabilities and support.
Both levels in uniform_component can be used unchanged. -/
theorem kept_good_law (F:Frame p k d){K W b R ρ e:ℝ}(z:Rows n p)(m:V p)
    (good:goodSample F K W b R ρ e z)(es:e≤1)(mw:‖m‖≤W):
    1-e≤(indexLaw n).real (keptIndices K z) ∧
    (∀ᵐ y ∂keptRows K z m,‖y-m‖≤K) ∧
    ∀t∈band b R,‖cf F (keptRows K z m) t‖≤ρ:=by
  have small:=good.1.trans_le es
  refine ⟨?_,kept_supported K z m small,?_⟩
  · rw [kept_mass];linarith [good.1]
  · intro t ht;rw [kept_cf F K z m t small];exact (good.2 m mw t ht).le

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.kept_good_law
