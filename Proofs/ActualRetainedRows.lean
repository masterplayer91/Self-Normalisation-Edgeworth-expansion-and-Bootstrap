import RetainedRowJet
import ActualRankIncrement
import RowCubeContractions
open MeasureTheory Set Filter Metric Finset
open scoped ContDiff Topology BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalGaussian EmpiricalCube CubeTensorMoments

/-- Genuine joint derivatives of a fitted-row reference probability at z=0.
The row multipliers can depend smoothly on BOTH lower row paths.
One takes their values at the base, after differentiation. -/
theorem rank_jet_from_multiplier (F:Plane×ℝ→ℝ)
    (germ:∃ V:Plane×ℝ→ℝ,ContDiff ℝ 6 V ∧ V (0,0)=1 ∧
      ∀ᶠ w:Plane×ℝ in 𝓝 (0,0), F w - F (w.1,0)=w.2*V w)
    (Q₁ Q₂ B₁₁ B₁₂ B₂₂:Plane→ℝ)
    (q₁:ContDiff ℝ 6 Q₁)(q₂:ContDiff ℝ 6 Q₂)(b₁:ContDiff ℝ 6 B₁₁)(b₂:ContDiff ℝ 6 B₁₂)(b₃:ContDiff ℝ 6 B₂₂):
    let g:=levelForm Q₁ Q₂ B₁₁ B₁₂ B₂₂
    let D:=fun t:Plane=>F (t,g t)-F (t,0)
    rowCoefficient 4 0 D=Q₁ 0 ∧ rowCoefficient 3 3 D=B₁₂ 0:=by
  intro g D
  obtain ⟨V,vs,vz,vg⟩:=germ
  have gs:ContDiff ℝ 6 g:=level_smooth 6 _ _ _ _ _ q₁ q₂ b₁ b₂ b₃
  have gz:g 0=0:=by simp [g,levelForm,rowMonomial]
  let φ:=fun t:Plane=>(t,g t);let W:=V ∘ φ
  have ps:ContDiff ℝ 6 φ:=contDiff_id.prodMk gs
  have ws:ContDiff ℝ 6 W:=vs.comp ps
  have at0:φ 0=(0,0):=Prod.ext rfl gz
  have Wz:W 0=1:=by change V (φ 0)=1;rw [at0,vz]
  have ll:Tendsto φ (𝓝 0) (𝓝 (0,0)):=at0 ▸ ps.continuous.continuousAt.tendsto
  let T:=levelForm (Q₁*W) (Q₂*W) (B₁₁*W) (B₁₂*W) (B₂₂*W)
  have eq:D=ᶠ[𝓝 0]T:=by
    filter_upwards [ll.eventually vg] with t hh
    change F (t,g t)-F (t,0)=_ at hh ⊢
    rw [hh];dsimp only [φ] ;change g t*W t=T t
    simp only [T,g,levelForm,rowMonomial,Pi.add_apply,Pi.mul_apply];ring
  have ret:=retained_response _ _ _ _ _ (q₁.mul ws) (q₂.mul ws) (b₁.mul ws) (b₂.mul ws) (b₃.mul ws)
  rw [coefficient_congr 4 0 eq,coefficient_congr 3 3 eq]
  change rowCoefficient 4 0 T=Q₁ 0*W 0 ∧ rowCoefficient 3 3 T=B₁₂ 0*W 0 at ret
  simpa only [Wz,mul_one] using ret

/-- The quartic and cubic--cubic *differential* coefficients of the actual
shifted Gaussian cube with fitted scatter and level. The covariance may
be arbitrary and correlated. -/
theorem fitted_reference_coefficients (p:ℕ)(A:Mat (p+1))(H:Plane→Entries (p+1))(v:Plane→Vec (p+1))(S:Plane→Entries (p+1))
    (sh:ContDiffAt ℝ 7 H 0)(sv:ContDiffAt ℝ 7 v 0)(ss:ContDiffAt ℝ 7 S 0)
    (vo:v 0=0)(pos:∀i,0<S 0 i i)(cov:A*A.transpose=Matrix.of (corrEntries (S 0)))
    (iv:Matrix.of (H 0)*(A*A.transpose)=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(al:η<a)(au:a<1-η)
    (sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K)
    (Q₁ Q₂ B₁₁ B₁₂ B₂₂:Plane→ℝ)
    (q₁:ContDiff ℝ 6 Q₁)(q₂:ContDiff ℝ 6 Q₂)(b₁:ContDiff ℝ 6 B₁₁)(b₂:ContDiff ℝ 6 B₁₂)(b₃:ContDiff ℝ 6 B₂₂):
    let u:=levelForm Q₁ Q₂ B₁₁ B₁₂ B₂₂
    let F:=fittedReference (p+1) H v S a
    let D:=fun t:Plane=>F (t,u t)-F (t,0)
    rowCoefficient 4 0 D=Q₁ 0 ∧ rowCoefficient 3 3 D=B₁₂ 0:=
  rank_jet_from_multiplier _ (gaussian_germ p 6 A H v S sh sv ss vo pos cov iv kp Kp ep al au sp) _ _ _ _ _ q₁ q₂ b₁ b₂ b₃
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.fitted_reference_coefficients
