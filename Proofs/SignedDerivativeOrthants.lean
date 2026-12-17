import CubicFaceCorrection
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion Cramer Specification Experiments FixedDimension RowCoefficient
open ProjectedSandwich (event factorLaw)
theorem native_derivative_orthants (k:ℕ)(hk:0<k)(T:ℝ){B M b ρ κ K:ℝ}
    (Bp:0≤B)(mp:0≤M)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V k)(xm:Measurable X)(r:Ω→ℝ)(A:Matrix (Fin k) (Fin k) ℝ){β:ℝ},
    let h:=(sqrt (n:ℝ))⁻¹
    let L:=(n:ℝ)^(11+5*(k:ℝ))
    Measurable r→(n:ℝ)⁻¹≤β→
    (∀x,0≤r x ∧ h*r x≤B) → (∀x,‖X x‖≤r x) →
    ((n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M) → ((n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β) →
    (∀j,∫x,X x j ∂μ=0)→(∀i j,(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j)→
    (∀i,(A*A.transpose) i i=1)→
    (∀v:V k,κ*rowEnergy v≤GaussianOrthant.bil (A*A.transpose) v v ∧
      GaussianOrthant.bil (A*A.transpose) v v≤K*rowEnergy v)→
    (∀t:V k,b≤‖t‖→‖t‖≤L→‖phi μ (linLoad X t)‖≤ρ)→
    ∀(s:Fin k→Bool)(t:V k),-T≤∑j,t j→
    |(transformedLaw (n:=n) μ X).real (event s t)-
      ((factorLaw A).real (event s t)+(sqrt (n:ℝ))⁻¹*(∑i,∑j,∑l,(∫x,X x i*X x j*X x l ∂μ)*GrowingGaussian.ddWord (GrowingGaussian.factorBox A (fun j=>Ici (t j))) [i,j,l] 0)/6)|≤C*β:=by
  obtain ⟨C,cp,base⟩:=signed_native_orthants k hk T Bp mp bp r0 r1 κp Kp
  refine ⟨C,cp,?_⟩;filter_upwards [base,eventually_ge_atTop (1:ℕ)] with n run hp
  intro Ω _ μ _ X xm r A β h L rm bb bd xb m2 m4 xc cov diag spec ann s t corner
  have n0:0<n:=by omega
  obtain ⟨ix,xi,ti,tc,mom,std,fac⟩:=native_third_inputs μ X xm r A Bp n n0 bd xb xc cov diag
  have sp:spectralBounds (nativeParent μ X xm) κ K:=fun v=>by simpa [←fac,GaussianOrthant.bil,rowEnergy,mul_assoc] using spec v
  have v:= run μ X xm r A rm bb bd xb m2 m4 xc cov diag spec ann s t corner
  rw [cubic_face_correction _ _ _ _ _ (le_refl 3) κp Kp mom std sp (fun i j=>congrFun (congrFun fac i) j)] at v
  simpa only [tc] using v
#print axioms native_derivative_orthants
end SelfNormalized.EmpiricalCube
