import SelfNormalized.Section823RunBracket
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
set_option maxHeartbeats 1000000
variable {n p : ℕ}

open Filter
open scoped Topology
namespace Heat
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Restrict the derivative first, then differentiate its application
to a constant diagonal direction. The hypothesis F(T,T)=a is local. -/
theorem diagonal_zero (F : E × E → ℝ) (C : E) (a : ℝ)
    (smooth : ContDiffAt ℝ 2 F (C,C))
    (level : ∀ᶠ T in 𝓝 C, F (T,T) = a) (v w : E) :
    fderiv ℝ (fderiv ℝ F) (C,C) (v,v) (w,w) = 0 := by
  let D := (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
  let ev := ContinuousLinearMap.apply ℝ ℝ (D w)
  have he : F ∘ D =ᶠ[𝓝 C] fun _ => a := level
  have localSmooth : ∀ᶠ T in 𝓝 C, ContDiffAt ℝ 2 F (D T) :=
    (D.continuous.tendsto C).eventually (smooth.eventually (by simp))
  have van : ev ∘ (fderiv ℝ F ∘ D) =ᶠ[𝓝 C] fun _ => (0:ℝ) := by
    filter_upwards [localSmooth, he.fderiv (𝕜:=ℝ)] with T ht hz
    rw [((ht.differentiableAt one_le_two).hasFDerivAt.comp T D.hasFDerivAt).fderiv,
      (hasFDerivAt_const a T).fderiv] at hz
    exact congrArg (fun L : E →L[ℝ] ℝ => L w) hz
  have second : DifferentiableAt ℝ (fderiv ℝ F) (D C) :=
    (smooth.fderiv_right (m:=1) le_rfl).differentiableAt le_rfl
  have der := ev.hasFDerivAt.comp C (second.hasFDerivAt.comp C D.hasFDerivAt)
  have zero := der.unique ((hasFDerivAt_const (0:ℝ) C).congr_of_eventuallyEq van)
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) zero

/-- Hessians are evaluated in the numerator covariance S (first slot)
and the fitted scatter T (second slot). Average the two orientations
of the mixed term before contraction. -/
abbrev Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × E →L[ℝ] E × E →L[ℝ] ℝ

def ss (H : Jet E) (v w : E) := H (v,0) (w,0)
def st (H : Jet E) (v w : E) := (H (v,0) (0,w) + H (0,v) (w,0))/2
def tt (H : Jet E) (v w : E) := H (0,v) (0,w)

theorem diagonal_sum (H : Jet E) (v w : E) :
    ss H v w + 2 * st H v w + tt H v w = H (v,v) (w,w) := by
  have diag (u : E) : (u,u) = (u,0) + (0,u) := by simp
  rw [diag v, diag w, map_add]
  simp only [ContinuousLinearMap.add_apply, map_add, ss, st, tt]
  ring

/-- In heat coordinates the fourth-cumulant contraction carries factor
4/24. The three covariance pairings have been combined against the
symmetric fourth derivative. m represents M₄ and q represents C ⊗ C. -/
def iidTerm (H : Jet E) (v w : E) (m q : ℝ) : ℝ :=
  (m-q)*tt H v w/2 + (m-q)*st H v w + (m-3*q)*ss H v w/6

def wildTerm (H : Jet E) (v w : E) (m r : ℝ) : ℝ :=
  (r-1)*m*tt H v w/2 + (r-1)*m*st H v w + (r-3)*m*ss H v w/6

/-- Exact discrepancy for arbitrary bilinear jets, even off a constant
diagonal. This uses no probabilistic realizability of the raw tensors. -/
theorem term_identity (H : Jet E) (v w : E) (m q : ℝ) :
    iidTerm H v w m q - (8*wildTerm H v w m 3 - 5*wildTerm H v w m (21/5))/3 =
      (m-q)/2 * H (v,v) (w,w) := by
  rw [← diagonal_sum]
  unfold iidTerm wildTerm
  ring

/-- The common term contains the matching skewness products. The
directions may be the symmetric upper-triangular coordinate matrices. -/
def iidCoefficient (H : Jet E) (e : ι → E) (M₄ : ι → ι → ℝ)
    (M₂ : ι → ℝ) (common : ℝ) : ℝ :=
  common + ∑ i, ∑ j, iidTerm H (e i) (e j) (M₄ i j) (M₂ i * M₂ j)

def wildCoefficient (H : Jet E) (e : ι → E) (M₄ : ι → ι → ℝ)
    (common r : ℝ) : ℝ :=
  common + ∑ i, ∑ j, wildTerm H (e i) (e j) (M₄ i j) r

theorem heat_identity (H : Jet E) (e : ι → E)
    (M₄ : ι → ι → ℝ) (M₂ : ι → ℝ) (common : ℝ) :
    iidCoefficient H e M₄ M₂ common -
      (8*wildCoefficient H e M₄ common 3 - 5*wildCoefficient H e M₄ common (21/5))/3 =
      ∑ i, ∑ j, (M₄ i j - M₂ i*M₂ j)/2 * H (e i,e i) (e j,e j) := by
  simp_rw [← term_identity, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold iidCoefficient wildCoefficient
  ring

/-- Recovery of the iid heat coefficient for every twice continuously
differentiable crossing with constant diagonal. The derivatives are
Fréchet derivatives of F itself. No assumption about the coefficient
identity, its mixed derivatives, or the sample moments is used. -/
theorem coefficient_identity (F : E × E → ℝ) (C : E) (a : ℝ)
    (smooth : ContDiffAt ℝ 2 F (C,C)) (level : ∀ᶠ T in 𝓝 C, F (T,T) = a)
    (e : ι → E) (M₄ : ι → ι → ℝ) (M₂ : ι → ℝ) (common : ℝ) :
    let H := fderiv ℝ (fderiv ℝ F) (C,C)
    iidCoefficient H e M₄ M₂ common =
      (8*wildCoefficient H e M₄ common 3 - 5*wildCoefficient H e M₄ common (21/5))/3 := by
  dsimp only
  apply sub_eq_zero.mp
  rw [heat_identity]
  simp only [diagonal_zero F C a smooth level, mul_zero, Finset.sum_const_zero]

end Heat
end SelfNormalized.TwoRunBounds
end
