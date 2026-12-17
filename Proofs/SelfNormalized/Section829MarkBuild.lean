import SelfNormalized.Section829MarkLocal
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
open SelfNormalized.CubeDensityChart
variable {x y d₀:Rows n p} {D K J A W:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}


variable [NeZero n] {f r₀:Rows n p→ℝ}

theorem build_local (dp:0<D) (tp:0<T) (an:0≤A) (bn:0≤B) (ln:0≤L) (kn:0≤K)
    (dist:∀x y, ‖shift d₀ x‖≤3*D → ‖shift d₀ y‖≤3*D →
      |f x-f y|≤L*‖nonlin x-nonlin y‖)
    (bound:∀x, ‖shift d₀ x‖≤3*D → |f x|≤B)
    (size:∀x, ‖shift d₀ x‖≤3*D → |f x|≤A*√(sixthWidth x))
    (near:∀x, ‖shift d₀ x‖≤3*D → |f x-r₀ x|≤K*sixthWidth x)
    (far:∀x, 2*D<‖shift d₀ x‖ → r₀ x=0):
    ∃g:Rows n p→ℝ,(∀x,|g x|≤T) ∧ (∀x,|g x|≤A*√(sixthWidth x)) ∧
    (∀x,|g x-r₀ x|≤(2/T*A^2+K)*sixthWidth x) ∧
    ∀x y,|g x-g y|≤(L+B/D)*‖nonlin x-nonlin y‖:=by
  let h:=localizedMark D d₀ f
  refine ⟨fun x=>mClip (-T) T (h x),fun x=>(mClip_bounds tp _).1,
    fun x=>(mClip_bounds tp _).2.1.trans (local_size dp an size x),?_,
    fun x y=>(mClip_lip ..).trans (local_dist dp dist bound ln bn x y)⟩
  intro x
  have a:h x^2≤A^2*sixthWidth x:=by
    rw [←sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (local_size dp an size x) 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt (sixthWidth_pos x).le]
  have c:=(mClip_bounds tp (h x)).2.2.trans (mul_le_mul_of_nonneg_left a (by positivity))
  exact (abs_sub_le _ (h x) _).trans ((add_le_add c (local_approx dp kn near far x)).trans_eq
    (by ring))
#print axioms build_local
end SelfNormalized.TwoRunBounds.Pop
end
