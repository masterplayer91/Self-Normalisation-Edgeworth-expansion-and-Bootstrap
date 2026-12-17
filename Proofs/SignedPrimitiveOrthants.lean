import SignedLinearCentral
import SignedContourBudget
import SignedReferenceEnergy
import BoundedSignedOrthant
open MeasureTheory ProbabilityTheory Real Complex Finset Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion Cramer Specification Experiments FixedDimension RowCoefficient
open ProjectedSandwich (event factorLaw)

/-- The one-sided fixed-dimensional signed Edgeworth theorem over mixed
open/closed upper orthants. The fourth moment is paid only through β. -/
theorem bounded_signed_fixed_orthants (k:ℕ)(hk:0<k)(T:ℝ){B M U b ρ κ K:ℝ}
    (Bp:0≤B)(mp:0≤M)(up:0≤U)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V k)(r:Ω→ℝ)(P:RowLaw k)(A:Matrix (Fin k) (Fin k) ℝ){β M₃:ℝ},
    let h:=(sqrt (n:ℝ))⁻¹
    let L:=(n:ℝ)^(11+5*(k:ℝ))
    Measurable X→Measurable r→(n:ℝ)⁻¹≤β→
    (∀x,0≤r x ∧ h*r x≤B) → (∀x,‖X x‖≤r x) →
    ((n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M) → ((n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β) →
    (∀j,Integrable (fun x=>X x j) μ)→(∀j,∫x,X x j ∂μ=0)→
    (∀i j,Integrable (fun x=>X x i*X x j) μ)→
    (∀i j,(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j)→
    (∀i j l,Integrable (fun x=>X x i*X x j*X x l) μ)→
    (∀i j l,(∫x,X x i*X x j*X x l ∂μ)=third P i j l)→
    0≤M₃→M₃≤U*sqrt n→momentBound P 3 M₃→standardRows P→spectralBounds P κ K→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→
    (∀t:V k,b≤‖t‖→‖t‖≤L→‖phi μ (linLoad X t)‖≤ρ)→
    ∀(s:Fin k→Bool)(t:V k),-T≤∑j,t j→
    |(transformedLaw (n:=n) μ X).real (event s t)-
      (∫x in event s t,frozenReference P A n 0 x ∂factorLaw A)|≤C*β:=by
  let K₀:=centralConstant B ((k:ℝ)*(B+1*B^2)) ((k:ℝ)*1) M
  let A₀:=tiltAmp k 1 B M
  let B₀:=signedEnvelope k κ K U
  let c₀:=tiltDamp k 1 B b ρ
  let c:=min c₀ (κ/4)
  let D₀:=Real.exp (K*k/2)*((20*Real.exp 1+1)*K₀^2)
  let E₀:=linearEnergy k κ U
  have l0:0<K₀:=by dsimp [K₀,centralConstant,rowRemainder];positivity
  have a0:0≤A₀:=(Real.exp_pos _).le
  have b0:0≤B₀:=by dsimp [B₀,signedEnvelope,absorbPolynomial];positivity
  have d0:0≤D₀:=by dsimp [D₀];positivity
  have e0:0≤E₀:=by dsimp [E₀,linearEnergy];positivity
  have cp:0<c:=lt_min (tiltDamp_pos k (zero_le_one' ℝ) Bp bp r0 r1) (by linarith)
  obtain ⟨Vcost,Vp,rate⟩:=two_band_integration k (K:=16*K₀^2) cp (by positivity) a0 b0 d0
  let C:=Real.exp ((k:ℝ)/2)*Vcost*Real.exp (T+1)+(k:ℝ)+E₀*((k:ℝ)+sqrt ((k:ℝ)*(4*(sqrt (2*π))⁻¹)))
  have Cpos:0<C:=by dsimp [C];positivity
  refine ⟨C,Cpos,?_⟩
  have cut :=((tendsto_rpow_atTop (by positivity:(0:ℝ)<11+5*(k:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2*b)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually rate,cut,eventually_ge_atTop (1:ℕ),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*(k:ℝ))] with n nrate d2 n1 kfit
  intro Ω _ μ _ X r P A β M₃ h L xm rm bb bd xb m2 m4 ix xc xi cov ti tc m30 m3b mom std sp fac ann s t ts
  have hn:0<n:=by omega
  have np:1≤(n:ℝ):=by exact_mod_cast n1
  let Q:=transformedLaw (n:=n) μ X
  let G:=factorLaw A
  let g:=frozenReference P A n 0
  have jz:∀j:Fin k,Integrable (fun _:Ω=>(0:V k) j) μ:=fun j=>integrable_const _
  have dz:∀j:Fin k,(∫_:Ω,(0:V k) j ∂μ)=0:=by simp
  have wz:physicalRow X (fun _=>0) 1 (sqrt (n:ℝ))⁻¹=X:=by funext x;simp [physicalRow]
  have v:=actual_side_fourier μ X (fun _=>0) xm measurable_const r rm 1 (by norm_num)
    (zero_le_one' ℝ) Bp bp r0 r1 d2 n hn ix jz xc dz bd xb (fun x=>by simp [sq_nonneg]) m2 (by simpa only [wz] using ann)
  simp only [wz] at v
  obtain ⟨qi,iq,full,rawfar⟩:=v
  letI : IsProbabilityMeasure Q := qi
  letI:IsProbabilityMeasure G:=inferInstanceAs (IsProbabilityMeasure (factorLaw A))
  let F:=transform Q (fun _=>1) id 1
  let R:=transform G g id 1
  have low(ξ:V k):
      let e:=∑j,(ξ j)^2;let y:=1+sqrt e
      16*K₀^2*β*y^6≤1→‖F ξ-R ξ‖≤D₀*β*y^6*Real.exp (-c*e):=by
    exact actual_signed_linear_central μ X xm r rm P A Bp mp κp Kp ((min_le_right ..).trans (by linarith :κ/4≤κ/2)) n hn bb std sp mom fac ix xc xi cov ti tc bd xb m2 m4 ξ
  have far(ξ:V k)(q:∀j,|ξ j|≤L):‖F ξ‖≤A₀*Real.exp (-c*min (rowEnergy ξ) n):=by
    have Lp:0≤L:=rpow_nonneg (Nat.cast_nonneg _) _
    have test:‖ξ‖≤L*sqrt n:=by
      have rr:=(pi_norm_le_iff_of_nonneg Lp).mpr (show ∀j,‖ξ j‖≤L by simpa [Real.norm_eq_abs] using q)
      apply rr.trans;apply le_mul_of_one_le_right Lp;simpa only [sqrt_one] using sqrt_le_sqrt np
    apply (rawfar ξ test).trans;apply mul_le_mul_of_nonneg_left _ a0;apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left c₀ (κ/4)) (le_min (energy_nonneg ξ) (Nat.cast_nonneg n))]
  have reg:=(frozen_reference_facts P A n 0 (le_refl 3) κp Kp mom std sp fac)
  have paid:=nrate bb F R (transform_measurable Q 1) (weighted_transform_measurable G g reg.1 1)
    full low far (signed_reference_damping hk hn P A m30 up κp Kp (min_le_right ..) mom m3b std sp fac)
  have diag(j:Fin k):(A*A.transpose) j j=1:=(fac j j).trans (std j).2
  exact bounded_signed_orthant Q G (ProjectedSandwich.factorLaw_marginal A diag) t ts s
    g reg.1 reg.2.1 iq (weighted_tilt_integrable A g reg.2.1 _) np kfit bb Vp.le e0
      (signed_reference_energy hk hn P A m30 up κp Kp mom m3b std sp fac) paid
#print axioms bounded_signed_fixed_orthants
theorem signed_fixed_orthants (k:ℕ)(hk:0<k){B M U b ρ κ K:ℝ}
    (Bp:0≤B)(mp:0≤M)(up:0≤U)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V k)(r:Ω→ℝ)(P:RowLaw k)(A:Matrix (Fin k) (Fin k) ℝ){β M₃:ℝ},
    let h:=(sqrt (n:ℝ))⁻¹
    let L:=(n:ℝ)^(11+5*(k:ℝ))
    Measurable X→Measurable r→(n:ℝ)⁻¹≤β→
    (∀x,0≤r x ∧ h*r x≤B) → (∀x,‖X x‖≤r x) →
    ((n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M) → ((n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β) →
    (∀j,Integrable (fun x=>X x j) μ)→(∀j,∫x,X x j ∂μ=0)→
    (∀i j,Integrable (fun x=>X x i*X x j) μ)→
    (∀i j,(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j)→
    (∀i j l,Integrable (fun x=>X x i*X x j*X x l) μ)→
    (∀i j l,(∫x,X x i*X x j*X x l ∂μ)=third P i j l)→
    0≤M₃→M₃≤U*sqrt n→momentBound P 3 M₃→standardRows P→spectralBounds P κ K→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→
    (∀t:V k,b≤‖t‖→‖t‖≤L→‖phi μ (linLoad X t)‖≤ρ)→
    ∀(s:Fin k→Bool)(t:V k),0≤∑j,t j→
    |(transformedLaw (n:=n) μ X).real (event s t)-
      (∫x in event s t,frozenReference P A n 0 x ∂factorLaw A)|≤C*β:=by
  simpa only [neg_zero] using bounded_signed_fixed_orthants k hk 0 Bp mp up bp r0 r1 κp Kp
#print axioms signed_fixed_orthants
end SelfNormalized.EmpiricalCube
