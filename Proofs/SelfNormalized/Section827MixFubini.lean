import SelfNormalized.Section827MixEnvelope
import SelfNormalized.Section827MixMatch
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}


variable [NeZero p] [NeZero n] {g:RankPlane p→ℂ} {μ:Measure (RankPlane p)}

theorem tilt_cont (n p:ℕ):
    Continuous (fun v:Rows n p×RankPlane p=>scatterPhase v.2 v.1 * evenPolynomial 1 v.1 v.2):=by
  have e:(fun v:Rows n p×RankPlane p=>scatterPhase v.2 v.1 * evenPolynomial 1 v.1 v.2)=
    fun v=>momentSum 0 (fun _=>1) (fun y=>mixArm (lin n v.2 y) (quad n v.2 y)) v.1+
      momentSum 1 (fun y=>evenSymbol 1 (lin n v.2 y) (quad n v.2 y))
        (fun y=>mixArm (lin n v.2 y) (quad n v.2 y)) v.1+
      momentSum 2 (fun y=>oddSymbol (lin n v.2 y) (quad n v.2 y))
        (fun y=>mixArm (lin n v.2 y) (quad n v.2 y)) v.1:=by
    funext v;exact exact_arms _ _
  rw [e]
  unfold momentSum oddSymbol evenSymbol mixArm rowNormal lin quad rawFeature
  fun_prop

def recoveredIntegral (g:RankPlane p→ℂ) (x:Rows n p):ℂ:=
  ∫z,g z*(scatterPhase z x * evenPolynomial 1 x z)

theorem recovered_fubini (hm:momentBound P 6 M) (wt:spectralWeight volume a m n U g):
    Integrable (recoveredIntegral g) (sample P n) ∧
    (∫x,recoveredIntegral g x ∂sample P n)=
      ∫z,g z*(∫x,scatterPhase z x * evenPolynomial 1 x z ∂sample P n):=by
  let F:=fun (x:Rows n p) z=>g z*(scatterPhase z x * evenPolynomial 1 x z)
  have mm:Measurable (Function.uncurry F):=(wt.1.comp measurable_snd).mul (tilt_cont n p).measurable
  have i:Integrable (Function.uncurry F) ((sample P n).prod volume):=by
    let B:ℝ:=1+(n.choose 1:ℝ)+(n.choose 2:ℝ)
    have si:Integrable (fun x:Rows n p=>B*shieldAll x) (sample P n):=(shield_int hm n).const_mul B
    refine (si.mul_prod wt.2.1).mono' mm.aestronglyMeasurable ?_
    filter_upwards with u
    simp only [Function.uncurry,F,norm_mul]
    rw [←norm_mul (scatterPhase _ _) (evenPolynomial ..)]
    exact (mul_le_mul_of_nonneg_left (mixedEnvelope u.1 u.2) (norm_nonneg _)).trans_eq
      (by unfold B;ring)
  refine ⟨i.integral_prod_left, (integral_integral_swap i).trans ?_⟩
  apply integral_congr_ae
  filter_upwards with z
  exact integral_const_mul ..

#print axioms recovered_fubini

end SelfNormalized.TwoRunBounds.Pop
end
