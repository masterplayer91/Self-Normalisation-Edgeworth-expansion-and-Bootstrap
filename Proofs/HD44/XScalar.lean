import HD44.XCenter
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open Uniform.Cubic.Weighted
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z W : Ω → ℂ} {t : Ω → ℝ} {r e u h H : ℝ}

variable {A B C D U V : ℂ}


def scalarCost := exp 1 * (2*(exp 4+keepCost)+23)
theorem scalarCost_nonneg : 0 ≤ scalarCost := by unfold scalarCost keepCost; positivity

theorem change_base {J J' T O : ℂ} (up : 0 < u) (ul : u ≤ 1)
    (ra : ‖A-B‖ ≤ u^4) (c : ‖C-T‖ ≤ 9*u^4) (ht : ‖T-1‖ ≤ 11*u^2) (ho : ‖O‖ ≤ 2*u^3)
    (err : ‖J-J'‖ ≤ exp A.re * ((exp 4+keepCost)*(u^4+u^4)))
    (hi : J' = Complex.exp A * (C+O)) :
    ‖J - Complex.exp B*(T+O)‖ ≤ ‖Complex.exp B‖ * scalarCost * u^4 := by
  have s := ra.trans (pow_le_one₀ up.le ul)
  have z := (Complex.re_le_norm (A-B)).trans s
  have ab : exp A.re ≤ ‖Complex.exp B‖ * exp 1 := by
    rw [Complex.norm_exp,←exp_add,Real.exp_le_exp]
    rw [Complex.sub_re] at z
    linarith
  have eu : ‖Complex.exp A - Complex.exp B‖ ≤ ‖Complex.exp B‖ * (u^4 * exp 1) := by
    rw [show Complex.exp A - Complex.exp B = Complex.exp B*(Complex.exp (A-B)-1) by
      rw [mul_sub,←Complex.exp_add,add_sub_cancel,mul_one],norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (rem1 _).trans ?_
    rw [pow_one]
    gcongr
  have t₀ : ‖T+O‖ ≤ 14 := by
    have hr := norm_sub_le_norm_sub_add_norm_sub T 1 0
    simp only [sub_zero,norm_one] at hr
    exact (norm_add_le _ _).trans (by linarith [pow_le_one₀ up.le ul (n:=2), pow_le_one₀ up.le ul (n:=3)])
  have b : ‖J'-Complex.exp B*(T+O)‖ ≤
      (‖Complex.exp B‖*exp 1)*(9*u^4)+(‖Complex.exp B‖*(u^4*exp 1))*14 := by
    rw [hi,show Complex.exp A*(C+O)-Complex.exp B*(T+O) =
      Complex.exp A*(C-T) + (Complex.exp A-Complex.exp B)*(T+O) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_exp A]
    gcongr
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add err b).trans ?_)
  have ck : 0 ≤ keepCost := by unfold keepCost; positivity
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right ab
    (show 0 ≤ (exp 4+keepCost)*(u^4+u^4) by positivity)) (le_refl _)) ?_

  unfold scalarCost; exact le_of_eq (by ring)

theorem raw_scalar [NeZero n] {R : Ω → ℂ} {y σ a : ℂ} {t' : Ω → ℝ}
    (g : RawGraded μ X Y Z W t r e) (g' : RawGraded μ (-X) Y Z W t' r e)
    (iy : expect μ Y = 0) (iz : expect μ Z = 0) (iw : expect μ W = 0)
    (hy : ∀ x, R x = Y x + y) (up : 0 < u) (ul : u ≤ 1)
    (small : 128*((n:ℝ)*r^3) ≤ u) (six : 128*((n:ℝ)*r^6) ≤ u^4)
    (err : n * (unitCost e * r^6 + exp 1 * ‖∫ x,X x ∂μ‖) ≤ u^4)
    (me : n * ‖∫ x,X x ∂μ‖ ≤ u^4)
    (ha : n * ‖(∫ x, X x^2/2 ∂μ)-a‖ ≤ u^4)
    (hs : n * ‖y-σ‖ ≤ u^4) (yo : ‖y‖ ≤ 1) :
    let J := ((Uniform.Cubic.Weighted.transform μ X Y Z W)^n +
      (Uniform.Cubic.Weighted.transform μ (-X) Y Z W)^n)/2
    let T := modified n μ X R a σ
    let O := oddSlot n (a3 μ X Y Z) (cross4 μ X Z) (cross5 μ X Y Z)
    ‖J - Complex.exp (n*a)*(T+O)‖ ≤ ‖Complex.exp (n*a)‖*scalarCost*u^4 ∧
      ‖T-1‖ ≤ 11*u^2 ∧ ‖O‖ ≤ 2*u^3 := by
  obtain ⟨ca,c,h,d⟩ := modified_close g iy iz hy up ul small six me ha hs yo
  have a₁ := g.power up ul small six err
  have a₂ := g'.power up ul small six (by simpa only [Pi.neg_apply,integral_neg,norm_neg] using err)
  rw [(symbol_reversal μ X Y Z W).1] at a₂
  refine ⟨change_base up ul ?_ c h d ?_ (monoJet_pair n g g' iz iw),h,d⟩
  · rw [←mul_sub,norm_mul,Complex.norm_natCast]; exact ca
  · rw [←sub_div,add_sub_add_comm,norm_div,Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by linarith only [a₁,a₂])

end HD44.Six.Counts.SparseRank.Pop
