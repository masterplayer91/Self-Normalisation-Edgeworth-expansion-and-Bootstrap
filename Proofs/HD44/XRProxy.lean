import HD44.XGrade
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


open Uniform.Cubic.Weighted
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z W : Ω → ℂ} {t : Ω → ℝ} {r e u : ℝ} {σ : ℂ}

theorem RawGraded.proxy (g : RawGraded μ X Y Z W t r e)
    (up : 0 < u) (ul : u ≤ 1)
    (rsmall : r ≤ 1/8) (small : 128*((n:ℝ)*r^3) ≤ u)
    (err : n * (unitCost e * r^6 + exp 1 * ‖∫ x,X x ∂μ‖) ≤ u^4)
    (cov : n * ‖a2 μ X Y - σ‖ ≤ u^4) :
    ∃ A : ℝ, 1/2 ≤ A ∧ ‖Uniform.Cubic.Weighted.transform μ X Y Z W‖ ≤ A ∧
      A^n ≤ ‖Complex.exp ((n:ℂ)*σ)‖ * exp 3 := by
  let f := Uniform.Cubic.Weighted.transform μ X Y Z W
  let a := a2 μ X Y
  let b := a3 μ X Y Z
  let c := a4 μ X Y Z W
  let d := a5 μ X Y Z W
  let h := rowH a b c d
  let R := defect f a b c d
  obtain ⟨b₁,c₁,d₁,r₁⟩ := g.local_bounds
  have r₀ := g.rp
  have ru : r ≤ 1 := g.ru.trans (by norm_num)
  have hh : ‖h‖ ≤ 128*r^3 := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      ((add_le_add (add_le_add b₁ c₁) d₁).trans ?_))
    linarith only [pow_le_pow_of_le_one r₀.le ru (show 3 ≤ 4 by decide),
      pow_le_pow_of_le_one r₀.le ru (show 3 ≤ 5 by decide),pow_nonneg r₀.le 3]
  have hs : n * ‖h‖ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans ?_
    linarith only [small,ul]
  have rs : n * ‖R‖ ≤ 1 :=
    ((mul_le_mul_of_nonneg_left r₁ (Nat.cast_nonneg n)).trans err).trans
      (pow_le_one₀ up.le ul)
  have ac : n*a.re ≤ n*σ.re + 1 := by
    have ac' := mul_le_mul_of_nonneg_left (Complex.re_le_norm (a-σ)) (Nat.cast_nonneg n)
    rw [Complex.sub_re] at ac'
    have s : n*‖a-σ‖ ≤ 1 := cov.trans (pow_le_one₀ up.le ul)
    linarith only [ac',s]
  refine ⟨exp (a.re+(‖h‖+‖R‖)),?_,?_,?_⟩
  · have sz : ‖a‖ ≤ (2*r)^2 := g.symbols.2.1.2
    have rt := rsmall
    have av := Complex.re_le_norm (-a)
    rw [Complex.neg_re,norm_neg] at av
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [av,sz,pow_le_pow_left₀ r₀.le rt 2,norm_nonneg h,norm_nonneg R]
  · change ‖f‖ ≤ _
    rw [factor_row f a b c d,norm_mul,Complex.norm_exp,exp_add]
    exact mul_le_mul_of_nonneg_left (local_exp ..) (exp_pos _).le
  · rw [←Real.exp_nat_mul,Complex.norm_exp,←exp_add,exp_le_exp,Complex.mul_re,
      Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    linarith only [hs,rs,ac]

end HD44.Six.Counts.SparseRank.Pop
