import SelfNormalized.Section839IntPopLevel
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}

open EvenFit (affineLayer affinePartial)
open EvenFit.One.Trilinear (Cubic monomial)
variable {Y:Vec p→ℝ} {L:ℝ}

/-- Local signed coefficient for a cut set J. It already includes the
cross term due to the common shift. -/
def movedTerm (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (s g:ℝ) (Y:Vec p→ℝ) (J:Finset (Fin p)) (v:Vec p) :=
  rowTerm P F s J v + (g*linLayer P F s J v)*Y v

def movedCorrection (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (s g:ℝ) (Y:Vec p→ℝ) (J:Finset (Fin p)) :=
  (∫ v, movedTerm P F s g Y J v ∂(P:Measure (Vec p)))/√n

theorem movedTerm_int (law:dataClass P M κ K)
    (h:HasScore (P:Measure (Vec p)) Y L) (J:Finset (Fin p)) :
    Integrable (movedTerm P F s g Y J) (P:Measure (Vec p)) := by
  have H (i:Fin p):Integrable (fun v=>v i*Y v) (P:Measure (Vec p)):=by
    have sqi:Integrable (fun v:Vec p=>v i^2) (P:Measure (Vec p)):=by
      by_contra bad
      have e:=(law.1 i).2.1
      rw [integral_undef bad] at e
      norm_num at e
    apply (sqi.add h.second).mono' ((measurable_pi_apply i).mul h.meas).aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_mul]
    change |v i| * |Y v| ≤ v i ^2 + Y v ^2
    nlinarith only [sq_abs (v i),sq_abs (Y v),sq_nonneg (|v i|-|Y v|),sq_nonneg (v i),sq_nonneg (Y v)]
  have cub:Cubic (rowTerm P F s J):=by
    unfold rowTerm
    by_cases e : J = ∅
    · simp only [if_pos e]
      intro u
      simp [EvenFit.One.Trilinear.coeff]
    simp only [if_neg e]
    apply Cubic.sum; intro a
    apply Cubic.sum; intro b
    apply Cubic.sum; intro c
    apply Cubic.smul
    exact monomial _ _ _
  refine (cubic_integrable law cub).add ?_
  simp only [linLayer,leg,mul_sum,sum_mul]
  apply integrable_finset_sum; intro i _
  apply integrable_finset_sum; intro j _
  simp_rw [mul_assoc g, mul_right_comm _ _ (Y _)]
  exact ((H _).mul_const _).const_mul _

theorem moved_assemble (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (s g:ℝ) (Y:Vec p→ℝ) (v:Vec p) :
    affinePartial (fun J=>movedTerm P F s g Y J v) (truncOrder (rate n p)) =
      movedShift n P F s g Y v := by
  simp only [affinePartial,affineLayer,movedTerm,movedShift,linearResponse,rowFunction,
    sum_add_distrib,mul_add,sum_mul,mul_sum]
  congr 1
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro J _
  ring

/-- Sum and integrate in either order. This step uses only moment
integrability and the actual order from the Bonferroni comparison. -/
theorem moved_sum [NeZero n] [NeZero p] (law:dataClass P M κ K)
    (h:HasScore (P:Measure (Vec p)) Y L) (small:logSize n p^3/n ≤ 1) :
    gaussianMaxCDF F s + partialSum (movedCorrection n P F s g Y) univ (lastIndex (rate n p))
      = movedLevel n P F s g Y := by
  have cut : lastIndex (rate n p)+1 = truncOrder (rate n p) := by
    have a := (order_rate small).1
    unfold lastIndex at a ⊢
    unfold truncOrder
    omega
  let c := movedTerm P F s g Y
  let U : Finset (Fin p) := univ
  let H := fun i (v:Vec p) => ∑ J ∈ U.powersetCard i, c J v
  have hi(i):Integrable (H i) (P:Measure (Vec p)):=
    integrable_finset_sum _ fun J _=>movedTerm_int law h J
  have he(i): (∫ v,H i v ∂(P:Measure (Vec p))) =
      ∑ J ∈ U.powersetCard i,∫ v,c J v ∂(P:Measure (Vec p)) :=
    integral_finset_sum _ fun J _=>movedTerm_int law h J
  unfold movedLevel
  congr 1
  rw [←funext (moved_assemble n P F s g Y)]
  change partialSum _ _ _ =
    (∫ v, ∑ i ∈ range (truncOrder (rate n p)), (-1:ℝ)^i*H i v ∂(P:Measure (Vec p)))/√n
  rw [integral_finset_sum _ (fun i _=>(hi i).const_mul ((-1:ℝ)^i))]
  simp_rw [integral_const_mul,he]
  simp only [partialSum,layer,cut,movedCorrection,Finset.sum_div,U,c]
  apply sum_congr rfl; intro i _
  rw [←Finset.sum_div,mul_div_assoc]

#print axioms moved_sum
end OrdinaryWildThreeHalves.Calibration.Endpoints
