import HD44.XRRawDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open Uniform.Cubic.Weighted
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z W : Ω → ℂ} {t : Ω → ℝ} {r e u h H : ℝ}

variable (g : RawGraded μ X Y Z W t r e)
include g
theorem RawGraded.fifth :
    ‖Uniform.Cubic.Weighted.transform μ X Y Z W - (1+(∫ x, X x ∂μ)+a2 μ X Y+a3 μ X Y Z+a4 μ X Y Z W+a5 μ X Y Z W)‖ ≤
    Uniform.Cubic.Weighted.price e*r^6 := by
  obtain ⟨ix,⟨i2,_⟩,⟨i3,_⟩,⟨i4,_⟩,⟨i5,_⟩⟩ := g.symbols
  have hx : Integrable (fun x => 1+X x) μ := (integrable_const (1:ℂ)).add ix
  have h2 : Integrable (fun x => 1+X x+p2 (X x) (Y x)) μ := hx.add i2
  have h3 : Integrable (fun x => 1+X x+p2 (X x) (Y x)+p3 (X x) (Y x) (Z x)) μ := h2.add i3
  have h4 : Integrable (fun x => 1+X x+p2 (X x) (Y x)+p3 (X x) (Y x) (Z x)+p4 (X x) (Y x) (Z x) (W x)) μ := h3.add i4
  have hi : Integrable (fun x => Complex.exp (X x+Y x+Z x+W x)) μ := by
    refine Integrable.mono' (integrable_const (exp e))
      ((Complex.continuous_exp.measurable.comp
        (((g.mx.add g.my).add g.mz).add g.mw)).aestronglyMeasurable) ?_
    filter_upwards [g.bounds] with x h
    exact (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr h.2.2.2.2.2)
  have eq : (∫ x, partial5 (X x) (Y x) (Z x) (W x) ∂μ) =
      1+(∫ x, X x ∂μ)+a2 μ X Y+a3 μ X Y Z+a4 μ X Y Z W+a5 μ X Y Z W := by
    unfold partial5 a2 a3 a4 a5
    rw [integral_add h4 i5,integral_add h3 i4,integral_add h2 i3,integral_add hx i2,
      integral_add (integrable_const _) ix,integral_const,measureReal_univ_eq_one,one_smul]
  have hall : Integrable (fun x => partial5 (X x) (Y x) (Z x) (W x)) μ := h4.add i5
  rw [←eq,Uniform.Cubic.Weighted.transform,←integral_sub hi hall]
  refine (norm_integral_le_of_norm_le (g.int.const_mul (Uniform.Cubic.Weighted.price e)) ?_).trans ?_
  · filter_upwards [g.bounds] with x h
    exact weighted_sixth h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left g.mom (by unfold Uniform.Cubic.Weighted.price;positivity)


theorem RawGraded.fifth_bias :
    ‖Uniform.Cubic.Weighted.transform μ X Y Z W - (1+a2 μ X Y+a3 μ X Y Z+a4 μ X Y Z W+a5 μ X Y Z W)‖ ≤
       Uniform.Cubic.Weighted.price e*r^6 + ‖∫ x, X x ∂μ‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add g.fifth ?_)
  exact le_of_eq (congrArg norm (by ring))

theorem RawGraded.local_bounds :
    let A := a2 μ X Y
    let B := a3 μ X Y Z
    let C := a4 μ X Y Z W
    let D := a5 μ X Y Z W
    ‖B‖ ≤ 8*r^3 ∧ ‖h2 A C‖ ≤ 32*r^4 ∧ ‖h3 A B D‖ ≤ 64*r^5 ∧
      ‖defect (Uniform.Cubic.Weighted.transform μ X Y Z W) A B C D‖ ≤ unitCost e * r^6 + exp 1 * ‖∫ x,X x ∂μ‖ := by
  obtain ⟨_,⟨_,i2⟩,⟨_,i3⟩,⟨_,i4⟩,⟨_,i5⟩⟩ := g.symbols
  have a := g.rp
  have h := row_error (by positivity) (by linarith [g.ru]) i2 i3 i4 i5 g.fifth_bias
  exact ⟨i3.trans_eq (by ring),(bound2 i2 i4).trans_eq (by ring),
    (bound3 i2 i3 i5).trans_eq (by ring),h.trans_eq (by unfold unitCost;ring)⟩

end HD44.Six.Counts.SparseRank.Pop
