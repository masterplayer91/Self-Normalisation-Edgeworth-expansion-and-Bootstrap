import SelfNormalized.Section825RunRare
import SelfNormalized.Section825RunCoarse
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

open SelfNormalized.Specification (momentBound)
variable [NeZero p] {b ρ M:ℝ}

/-- One measurable, integrable envelope for the full third-order
characteristic-function error under both run laws and *all* admissible
weights. The expectation costs order n⁻² without truncating the error.
Only the third moments of the raw coordinates enter this estimate. -/
theorem third_order_mean (P:RowLaw p) (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (mom:momentBound P 3 M) :
    ∃ a:ℝ, 0<a ∧ ∀ (U:ℝ), 0<U → ∀ m:ℕ, ∃ C:ℝ, 0<C ∧
    ∀ n:ℕ, ∀ [NeZero n],
      let Q:=Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
      ∃ L:Rows n p→ℝ, Measurable L ∧ Integrable L Q ∧
        (∫ x,L x ∂Q) ≤ C/(n:ℝ)^2 ∧
        ∀ (x:Rows n p) (ν:ProbabilityMeasure ℝ), ν=runOneLaw ∨ ν=runTwoLaw →
          ∀(μ:Measure (RankPlane p)) (g:RankPlane p→ℂ),
          spectralWeight μ a m n U g →
          Integrable (fun z=>g z*thirdError ν x z) μ ∧
          (∫ z,‖g z*thirdError ν x z‖ ∂μ) ≤ L x := by
  obtain ⟨a,ap,design⟩:=weighted_damping_design P gap bp ru
  refine ⟨a,ap,?_⟩
  intro U up m
  obtain ⟨A,apr,rare⟩:=design (m+4)
  let B:=((60000:ℝ)^4*(8*(1+p*M))^4)
  let H:=U*(expCost a m+1)
  have hp:0<H:=by have:=expCost_pos ap m; unfold H; positivity
  have bn:0≤B:=by unfold B;positivity
  refine ⟨(4*B)*H+A*(64*U),by positivity,?_⟩
  intro n inst Q
  letI : IsProbabilityMeasure Q:=Measure.pi.instIsProbabilityMeasure _
  let T: Set (Rows n p):={x | ¬ PathDamping (rawFeature p 4) a x}
  let S:=toMeasurable Q T
  have sm:MeasurableSet S:=measurableSet_toMeasurable _ _
  let L:=fun x:Rows n p=>4*rowBill x*H
  let R:=(n:ℝ)^(m+4)*(64*U)
  obtain ⟨i,bd⟩:=rowBill_mean (n:=n) P M mom
  have im: Measurable (rowBill:Rows n p→ℝ):=by
    unfold rowBill distinctFour rowAmp
    refine measurable_const.mul (Finset.measurable_sum _ (fun D _=>Finset.measurable_prod _ ?_))
    intro i _
    exact (measurable_const.add ((raw_height_meas p).comp (measurable_pi_apply i))).pow_const _
  have lm:Measurable L:=(measurable_const.mul im).mul_const _
  have il:Integrable L Q:=(i.const_mul _).mul_const _
  have ir:Integrable (S.indicator (fun _=>R)) Q:=(integrable_const _).indicator sm
  refine ⟨fun x=>L x+S.indicator (fun _=>R) x, lm.add (measurable_const.indicator sm),
    il.add ir,?_,?_⟩
  · rw [integral_add il ir,integral_indicator_const _ sm,smul_eq_mul]
    have ilb:(∫ x,L x ∂Q) ≤ (4*B)*H/(n:ℝ)^2:=by
      unfold L
      rw [integral_mul_const,integral_const_mul]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bd
        (by norm_num:(0:ℝ)≤4)) hp.le).trans_eq ?_
      unfold B; ring
    have irb:Q.real S * R ≤ A*(64*U)/(n:ℝ)^2:=by
      have e: Q.real S=Q.real T:=by unfold S Measure.real; rw [measure_toMeasurable]
      rw [e]
      have b:(n:ℝ)^(m+4)*Q.real T≤A/(n:ℝ)^2:=rare n
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right b
        (by positivity:(0:ℝ)≤64*U)).trans_eq (by ring))
      unfold R;ring
    rw [add_div]
    exact add_le_add ilb irb
  intro x ν law μ g wt
  dsimp only
  by_cases bad:x∈S
  · rw [Set.indicator_of_mem bad]
    have ln:0≤L x:=mul_nonneg (mul_nonneg (by norm_num) (rowBill_nn _)) hp.le
    exact ⟨(third_integrable law x wt.1 wt.2.1).1,
      (coarse_integrated law x wt).trans (le_add_of_nonneg_left ln)⟩
  rw [Set.indicator_of_not_mem bad,add_zero]
  have good:PathDamping (rawFeature p 4) a x:=Classical.byContradiction
    fun f=>bad (subset_toMeasurable Q T f)
  exact third_integrated law good ap up.le wt

#print axioms third_order_mean
end SelfNormalized.TwoRunBounds
end
