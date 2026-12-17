import GaussianCubeLevel
import EvenLevelJets
open MeasureTheory Finset Set
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification

variable {p:ℕ} [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ)
variable (diag : ∀i,(A*A.transpose) i i=1)

/-- The genuine Gaussian cube probability at its own critical value.
This is the zero-order reference used with shifts in cubic and quartic marks. -/
def refProb (b:ℝ):ℝ:=radiusCDF A (factorRadius A b)

include diag

private theorem refProb_eq {η b:ℝ} (ηp:0<η) (hb:0<b ∧ b≤1-η) : refProb A b=b :=
  (gaussian_cube_level A diag ηp hb.1 hb.2).2.2.2

/-- The fourth-mark contribution to the rank-unit Taylor coefficient,
computed directly by probabilities of two actual Gaussian cubes. -/
theorem quartic_level_response {a η s c:ℝ} (ηp:0<η) (s0:s≠0)
    (a0:0<a ∧ a≤1-η) (sh:0<a+s*c ∧ a+s*c≤1-η):
    (refProb A (a+s*c)-refProb A a)/s=c := by
  rw [refProb_eq A diag ηp sh,refProb_eq A diag ηp a0]
  field_simp

/-- The two-row cubic contribution is a mixed difference. All four Gaussian
critical values are taken at the corresponding *shifted* central levels. The
identity is exact at finite increments, including for nonsymmetric bilinear B. -/
theorem mixed_cubic_level_response {E:Type*} [AddCommGroup E] [Module ℝ E]
    (B:E→ₗ[ℝ]E→ₗ[ℝ]ℝ) (x y:E) {a η s t:ℝ}
    (ηp:0<η) (sp:s≠0)(tp:t≠0) (a0:0<a ∧ a≤1-η)
    (hx:0<a+B (s • x) (s • x) ∧ a+B (s • x) (s • x)≤1-η)
    (hy:0<a+B (t • y) (t • y) ∧ a+B (t • y) (t • y)≤1-η)
    (hxy:0<a+B (s • x+t • y) (s • x+t • y) ∧
      a+B (s • x+t • y) (s • x+t • y)≤1-η) :
    (refProb A (a+B (s • x+t • y) (s • x+t • y))-
     refProb A (a+B (s • x) (s • x))-refProb A (a+B (t • y) (t • y))+
     refProb A a)/(s*t)=B x y + B y x := by
  rw [refProb_eq A diag ηp hxy,refProb_eq A diag ηp hx,refProb_eq A diag ηp hy,refProb_eq A diag ηp a0]
  apply (div_eq_iff (mul_ne_zero sp tp)).mpr
  simp [LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  <;> ring

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.quartic_level_response
#print axioms SelfNormalized.EmpiricalCube.mixed_cubic_level_response
