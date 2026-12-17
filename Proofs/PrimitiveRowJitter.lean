import RowJitterGap
import EmpiricalComponentPhase
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.PolynomialJitter
open PolynomialBandShift EmpiricalFrequency TrueBoundedComponent Specification Experiments

theorem flag_expect {p:ℕ}(P:RowLaw p){q M D:ℝ}(mom:momentBound P q M)(q0:0≤q)(dp:0<D):
    (∫y,flag D y ∂(P:Measure (V p)))≤p*(M/D^q):=by
  let S:={x:V p|D<‖x‖}
  have ms:MeasurableSet S:=measurableSet_lt measurable_const measurable_id.norm
  have e:flag (p:=p) D=S.indicator (fun _=>1):=by ext x;simp [flag,S,Set.indicator]
  rw [e]
  change (∫y,S.indicator (1:V p→ℝ) y ∂(P:Measure (V p)))≤_
  rw [integral_indicator_one ms]
  have sub:S⊆⋃j∈(univ:Finset (Fin p)),{x : V p | D < abs (x j)}:=by
    intro y hy
    simp only [mem_iUnion,Finset.mem_univ,exists_prop,true_and,Set.mem_setOf_eq]
    by_contra! no
    have b:‖y‖≤D:=(pi_norm_le_iff_of_nonneg dp.le).2 fun j=>by simpa only [Real.norm_eq_abs] using no j
    exact not_lt_of_ge b hy
  apply (measureReal_mono sub).trans
  simpa using CutProjection.projection_deletion P univ mom q0 dp

theorem flag_uniform {p:ℕ}{q M e:ℝ}(q0:0<q)(m0:0≤M)(ep:0<e):
    ∃D:ℝ,0<D ∧ ∀P:RowLaw p,momentBound P q M → (∫y,flag D y ∂(P:Measure (V p)))≤e:=by
  let A:=1+(p:ℝ)*M/e
  have ap:0<A:=by dsimp [A];positivity
  let D:=A^q⁻¹
  have dp:0<D:=rpow_pos_of_pos ap _
  refine ⟨D,dp,fun P h=> (flag_expect P h q0.le dp).trans ?_⟩
  rw [show D^q=A from rpow_inv_rpow ap.le q0.ne']
  rw [←mul_div_assoc,div_le_iff₀ ap]
  dsimp only [A]
  have h:(p:ℝ)*M/e*e=(p:ℝ)*M:=div_mul_cancel₀ _ ep.ne'
  nlinarith only [h,ep]

def noise {p:ℕ}(D:ℝ)(P:RowLaw p):Measure (V p):=
  (P:Measure (V p)).map (win D)

instance noise_probability {p:ℕ}(D:ℝ)(P:RowLaw p):IsProbabilityMeasure (noise D P):=by
  haveI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  exact isProbabilityMeasure_map (win_meas D).aemeasurable

theorem noise_bounded {p:ℕ}(P:RowLaw p){D:ℝ}(dp:0≤D):∀ᵐ y ∂noise D P,‖y‖≤D:=by
  apply ae_map_iff (win_meas D).aemeasurable (measurableSet_le measurable_id.norm measurable_const) |>.2
  filter_upwards with y
  dsimp only [win];split <;>simp_all

theorem noise_gap {p k d:ℕ}(F:Frame p k d)(P:RowLaw p)(D:ℝ)(t:V k):
    ‖cf F (noise D P) t‖≤‖cf F (P:Measure (V p)) t‖+2*∫y,flag D y ∂(P:Measure (V p)):=by
  haveI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  unfold cf noise
  rw [integral_map (win_meas D).aemeasurable (cont_phase F t).measurable.aestronglyMeasurable]
  exact win_mean (P:Measure (V p)) F id measurable_id D t

/-- Uniform across the generating law and the empirical bounded component.
The jitter reference is derived by truncating that same population; its gap is
a consequence of the finite polynomial moment and its original polynomial gap. -/
theorem jitter_of_population {p k d:ℕ}(F:Frame p k d){q M e:ℝ}(qp:0<q)(mp:0≤M)(ep:0<e):
    ∃D C:ℝ,0<D ∧ 1≤C ∧ ∀P:RowLaw p,momentBound P q M →
      ∀(μ:Measure (V p))[IsProbabilityMeasure μ],(∀ᵐ y ∂μ,‖y‖≤D) →
      ∀{σ b b₀ ρ ρ₀:ℝ},0<σ→σ≤1→0≤b→0≤b₀→
      (∀t:V k,b≤‖t‖ → ‖t‖≤C^2*b₀/σ^d → ‖cf F μ t‖≤ρ) →
      (∀t:V k,b₀≤‖t‖ → ‖cf F (P:Measure (V p)) t‖≤ρ₀) →
      ∀t:V k,C*b≤‖t‖ → ‖cf F (rowJitter μ (noise D P) σ) t‖≤max ρ (ρ₀+2*e):=by
  obtain ⟨D,dp,each⟩:=flag_uniform (p:=p) qp mp ep
  obtain ⟨C,C1,go⟩:=jitter_exterior F D
  refine ⟨D,C,dp,C1,?_⟩
  intro P mom μ ip sup σ b b₀ ρ ρ₀ sp su bp b'p finite gap
  exact go μ (noise D P) sup (noise_bounded P dp.le) sp su bp b'p finite
    (fun t ht=>(noise_gap F P D t).trans (add_le_add (gap t ht) (mul_le_mul_of_nonneg_left (each P mom) (by norm_num))))

end SelfNormalized.PolynomialJitter
#print axioms SelfNormalized.PolynomialJitter.jitter_of_population
