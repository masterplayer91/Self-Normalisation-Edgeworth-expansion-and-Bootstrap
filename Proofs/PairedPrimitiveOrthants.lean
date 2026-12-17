import PairedSourceLaw
open MeasureTheory ProbabilityTheory Real Complex Finset Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion Cramer
open ProjectedSandwich (event factorLaw)

/-- Primitive finite-band linearized-orthant theorem. A single centered X is
perturbed by hD, with D allowed quadratic size and arbitrary dependence on X.
The two probabilities are the actual iid laws of opposite linear orientations.
All constants are uniform over fourth moments, which can grow through β/h²,
empirical discreteness, and the thresholds. -/
theorem paired_primitive_orthants (k:ℕ){J B M b ρ κ K:ℝ}
    (jp:1≤J)(Bp:0≤B)(mp:0≤M)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X D:Ω→V k)(r:Ω→ℝ)(A:Matrix (Fin k) (Fin k) ℝ){β:ℝ},
    let h:=(sqrt (n:ℝ))⁻¹
    let L:=(n:ℝ)^(11+5*(k:ℝ))
    let W:=fun sg:ℝ=>physicalRow X D sg h
    Measurable X→Measurable D→Measurable r→(n:ℝ)⁻¹≤β→
    (∀x,0≤r x ∧ h*r x≤B) → (∀x,‖X x‖≤r x) → (∀x,‖D x‖≤J*r x^2) →
    ((n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M) → ((n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β) →
    (∀j,Integrable (fun x=>X x j) μ)→(∀j,Integrable (fun x=>D x j) μ)→
    (∀j,∫x,X x j ∂μ=0)→(∀j,∫x,D x j ∂μ=0)→
    (∀i j,Integrable (fun x=>X x i*X x j) μ)→
    (∀i j,(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j)→(∀j,(A*A.transpose) j j=1)→
    (∀v:V k,κ*rowEnergy v≤GaussianOrthant.bil (A*A.transpose) v v ∧
      GaussianOrthant.bil (A*A.transpose) v v≤K*rowEnergy v)→
    (∀sg:ℝ, |sg|=1→∀t:V k,b≤‖t‖→‖t‖≤L→‖phi μ (linLoad (W sg) t)‖≤ρ)→
    ∀(s:Fin k→Bool)(t:V k),0≤∑j,t j→
    |((transformedLaw (n:=n) μ (W 1)).real (event s t)+
      (transformedLaw (n:=n) μ (W (-1))).real (event s t))/2-
      (factorLaw A).real (event s t)|≤C*β:=by
  let K₀:=centralConstant B ((k:ℝ)*(B+J*B^2)) ((k:ℝ)*J) M
  let A₀:=tiltAmp k J B M
  let B₀:=Real.exp (K*k/2)
  let c₀:=tiltDamp k J B b ρ
  let c:=min c₀ (κ/2)
  let D₀:=B₀*((20*Real.exp 1+1)*K₀^2)
  have Jp:0≤J:=zero_le_one.trans jp
  have l0:0<K₀:=by
    dsimp [K₀,centralConstant,rowRemainder];positivity
  have a0:0≤A₀:=(Real.exp_pos _).le
  have b0:0≤B₀:=(Real.exp_pos _).le
  have d0:0≤D₀:=by dsimp [D₀];positivity
  have cp:0<c:=lt_min (tiltDamp_pos k Jp Bp bp r0 r1) (by linarith)
  obtain ⟨Vcost,Vp,rate⟩:=two_band_integration k (K:=16*K₀^2) cp (by positivity) a0 b0 d0
  let C:=Real.exp ((k:ℝ)/2)*Vcost*Real.exp 1+2*(k:ℝ)+sqrt ((k:ℝ)*(4*(sqrt (2*π))⁻¹))
  have Cpos:0<C:=by dsimp [C];positivity
  refine ⟨C,Cpos,?_⟩
  have cut :=((tendsto_rpow_atTop (by positivity:(0:ℝ)<11+5*(k:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2*b)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually rate,cut,eventually_ge_atTop (1:ℕ),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*(k:ℝ))] with n nrate d2 n1 kfit
  intro Ω _ μ _ X D r A β h L W xm dm rm bb bnd xb db m2 m4 ix ixd xc dc xi cov diag ss ann s t ts
  have hn:0<n:=by omega
  have np:1≤(n:ℝ):=by exact_mod_cast n1
  let P:=fun sg=>transformedLaw (n:=n) μ (W sg)
  let G:=factorLaw A
  have sides(sg:ℝ)(su:|sg|=1):IsProbabilityMeasure (P sg) ∧ Integrable (fun x=>Real.exp (dot 1 x)) (P sg) ∧
      (∀ξ,‖transform (P sg) (fun _=>1) id 1 ξ‖≤A₀) ∧
      (∀ξ,‖ξ‖≤L*sqrt n→‖transform (P sg) (fun _=>1) id 1 ξ‖≤A₀*Real.exp (-c₀*min (rowEnergy ξ) n)):=
    actual_side_fourier μ X D xm dm r rm sg su Jp Bp bp r0 r1 d2 n hn ix ixd xc dc bnd xb db m2 (ann sg su)
  obtain ⟨ppr,pi',pall,pfar⟩:=sides 1 (by norm_num)
  obtain ⟨mpr,mi',mall,mfar⟩:=sides (-1) (by norm_num)
  letI :=ppr;letI:=mpr
  let Q:=mixLaws (P 1) (P (-1))
  haveI:IsProbabilityMeasure Q:=inferInstanceAs (IsProbabilityMeasure (mixLaws (P 1) (P (-1))))
  haveI:IsProbabilityMeasure G:=inferInstanceAs (IsProbabilityMeasure (factorLaw A))
  let F:=transform Q (fun _=>1) id 1
  let R:=transform G (fun _=>1) id 1
  have sumF(ξ):F ξ=pairTransform (n:=n) μ X D ξ:=transform_mixture (P 1) (P (-1)) 1 ξ pi' mi'
  have full(ξ):‖F ξ‖≤A₀:=by rw [sumF];exact norm_pair_le (pall ξ) (mall ξ)
  have low(ξ:V k):
      let e:=∑j,(ξ j)^2;let y:=1+sqrt e
      16*K₀^2*β*y^6≤1→‖F ξ-R ξ‖≤D₀*β*y^6*Real.exp (-c*e):=by
    intro e y sm;rw [sumF];exact actual_pair_central μ X D xm dm r rm A jp Bp mp (min_le_right ..) n hn bb ix ixd xc dc xi cov ss bnd xb db m2 m4 ξ sm
  have far(ξ:V k)(q:∀j,|ξ j|≤L):‖F ξ‖≤A₀*Real.exp (-c*min (rowEnergy ξ) n):=by
    have Lp:0≤L:=rpow_nonneg (Nat.cast_nonneg _) _
    have test:‖ξ‖≤L*sqrt n:=by
      have bound:= (pi_norm_le_iff_of_nonneg Lp).mpr (show ∀j,‖ξ j‖≤L by simpa [Real.norm_eq_abs] using q)
      apply bound.trans;apply le_mul_of_one_le_right Lp;simpa only [sqrt_one] using sqrt_le_sqrt np
    rw [sumF]
    have ff:=norm_pair_le (pfar ξ test) (mfar ξ test)
    apply ff.trans;apply mul_le_mul_of_nonneg_left _ a0;apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left c₀ (κ/2)) (le_min (energy_nonneg ξ) (Nat.cast_nonneg n))]
  have rg(ξ):‖R ξ‖≤B₀*Real.exp (-c*rowEnergy ξ):=by
    apply (gaussian_contour_damping A ss ξ).trans;apply mul_le_mul_of_nonneg_left _ b0;apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c₀ (κ/2)) (energy_nonneg ξ)]
  have paid:=nrate bb F R (transform_measurable Q 1) (transform_measurable G 1) full low far rg
  have result:=ordinary_orthant_from_integral Q G (ProjectedSandwich.factorLaw_marginal A diag)
    t ts s (mix_integrable (P 1) (P (-1)) pi' mi') (gaussian_tilt_integrable A 1) np kfit bb Vp.le paid
  change |(mixLaws (P 1) (P (-1))).real (event s t)-G.real (event s t)|≤C*β at result
  rw [mix_real] at result
  exact result
#print axioms paired_primitive_orthants
end SelfNormalized.EmpiricalCube
