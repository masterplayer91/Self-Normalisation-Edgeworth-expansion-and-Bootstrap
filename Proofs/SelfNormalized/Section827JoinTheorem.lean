import SelfNormalized.Section827JoinIndependent
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable [NeZero p] {M κ U b ρ η D B C c K T:ℝ}
variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

variable {x:Rows n p} {V L:ℝ}

namespace Pop

/-- The two independent samples have n rows each. Each conditional quantile
is fitted on the entire first sample, using its own weighted scatter. -/
theorem independent_two_run (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,∀[NeZero n],∀a∈Icc η (1-η),
      |independentCoverage P n a-a| ≤ C/(n:ℝ)^2:=by
  obtain ⟨G,gp,m⟩:=mean_calibration P std hm sp kp up gap bp ru ep eu
  obtain ⟨V,vp,f⟩:=rank_variation P std hm sp kp up gap bp ru (half_pos ep) (by linarith)
  have op:0<outerPrice η:=by unfold outerPrice;positivity
  refine ⟨V+outerPrice η*G,by positivity,?_⟩
  intro n inst a ha
  refine (independent_estimate P n ep ha vp.le (f n)).trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (m n a ha) op.le)).trans_eq ?_)
  ring

def reuseEffect (P:RowLaw p) (n:ℕ) (a:ℝ):ℝ:=
  coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-independentCoverage P n a

/-- Both representations refer to the original single-sample algorithm.
The signed strip uses the exact displacement, including all jumps. -/
theorem two_run_signed_expansion (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,∀[NeZero n],∀a∈Icc η (1-η),
      let e:=coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-a
      |e-residual P n a|+|e-reuseEffect P n a|+
        (∫x,displacement a x^2 ∂sample P n)≤C/(n:ℝ)^2:=by
  obtain ⟨G,gp,m⟩:=mean_calibration P std hm sp kp up gap bp ru ep eu
  obtain ⟨V,vp,f⟩:=independent_two_run P std hm sp kp up gap bp ru ep eu
  refine ⟨G+V,by positivity,?_⟩
  intro n inst a ha e
  have y:e-reuseEffect P n a=independentCoverage P n a-a:=by unfold e reuseEffect;ring
  rw [y]
  unfold e
  rw [crossing_identity P n (ep.trans_le ha.1) (by linarith [ha.2]),add_div]
  linarith only [m n a ha,f n a ha]

#print axioms independent_two_run
#print axioms two_run_signed_expansion
end Pop

end SelfNormalized.TwoRunBounds
end
