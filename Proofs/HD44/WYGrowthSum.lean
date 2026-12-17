import HD44.WYGrowthBase
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

variable {D g : ℝ} {W : Weights p D} {v : I → ℝ}
variable {P : RowLaw p} {j : ι → Coord p}

theorem contracted_growth (ne : I.Nonempty) (rp : 1 ≤ R) (bp : 1 ≤ B)
    (mass : ∑ i, ‖MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t))
      θ (extendI I v) 1 i‖ ≤ A * (I.card:ℝ) * R)
    (approx : (l : ℕ) → (Fin l → TrialPoly.Term p) → ℂ)
    (word : ∀ l < 4, ∀ f : Fin l → TrialPoly.Term p,
      Fintype.card (MarkLF.wordSlots faceDegree f) < 4 →
      ‖approx l f‖ ≤ B^I.card * R^6) :
    ‖contracted Y q t θ I v approx - 1‖ ≤ growthPrice A B^I.card * R^9 := by
  let T := (max 1 A * 2)^3 * B
  let D := T ^ I.card * R^9
  have tp : 1 ≤ T := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by norm_num))) bp
  have dp : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ tp) (one_le_pow₀ rp)
  have h : ‖contracted Y q t θ I v approx‖ ≤ 4*D := by
    unfold contracted
    dsimp only
    refine (norm_sum_le ..).trans (le_trans (b:=∑ _ ∈ range 4, D) ?_ ?_)
    · exact sum_le_sum fun l hl => growth_layer ne rp bp _ mass approx l (mem_range.mp hl)
        (word l (mem_range.mp hl))
    · rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      exact le_rfl
  refine (norm_sub_le ..).trans ?_
  rw [norm_one,growthPrice,mul_pow 5, mul_assoc]
  change _ ≤ 5^I.card * D
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 5) ne.card_pos.ne') (zero_le_one.trans dp))
  linarith only [h,dp]

end HD44.Six.Counts.SparseRank.Tiles
