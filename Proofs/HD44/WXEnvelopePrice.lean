import HD44.WXEnvelopeSum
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

def rowScale (L H : ℝ) := max 1 (100*(L+1+H))*2
def rowFactor (L H : ℝ) := ((rowScale L H*16)^6*16)^4

theorem rowScale_one (L H : ℝ) : 1 ≤ rowScale L H :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by norm_num)

theorem rowFactor_one (L H : ℝ) : 1 ≤ rowFactor L H :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (rowScale_one _ _) (by norm_num))) (by norm_num))

theorem row_card_price (ne : I.Nonempty) (hj : Fintype.card ι < 4) :
    (Fintype.card (RowIdx I ι):ℝ) ≤ 16^I.card := by
  have h : Fintype.card (RowIdx I ι) ≤ 8*I.card := by
    simp only [RowIdx,Fintype.card_sum,Fintype.card_unit,Fintype.card_coe]
    have ip := ne.card_pos
    omega
  have t : (I.card:ℝ) ≤ 2^I.card := by exact_mod_cast Nat.lt_two_pow_self.le
  have h' : (Fintype.card (RowIdx I ι):ℝ) ≤ 8*I.card := by exact_mod_cast h
  refine h'.trans ?_
  rw [show (16:ℝ)=8*2 by norm_num,mul_pow]
  exact mul_le_mul (le_self_pow₀ (by norm_num) ne.card_pos.ne') t (by positivity) (by positivity)

theorem row_scale_price (ne : I.Nonempty) :
    100*(L+1+H)*(I.card:ℝ) ≤ rowScale L H ^ I.card := by
  have t : (I.card:ℝ) ≤ 2^I.card := by exact_mod_cast Nat.lt_two_pow_self.le
  unfold rowScale
  rw [mul_pow]
  have s := le_max_left (1:ℝ) (100*(L+1+H))
  exact mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ s ne.card_pos.ne')) t
    (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans s) _)

theorem row_exponent (ne : I.Nonempty) (ln : 0 ≤ L) (hn : 0 ≤ H)
    (hj : Fintype.card ι < 4) {e d : ℕ} (he : e ≤ 6) (hd : d ≤ 4) :
    (((100*(L+1+H)*(I.card:ℝ))*(Fintype.card (RowIdx I ι):ℝ))^e *
       (Fintype.card (RowIdx I ι):ℝ))^d ≤ rowFactor L H ^ I.card := by
  let R := rowScale L H * 16
  have rp : 1 ≤ R := one_le_mul_of_one_le_of_one_le (rowScale_one _ _) (by norm_num)
  have h := row_card_price ne hj
  have hnR := zero_le_one.trans rp
  have r : (100*(L+1+H)*(I.card:ℝ)) * (Fintype.card (RowIdx I ι):ℝ) ≤ R^I.card := by
    unfold R
    rw [mul_pow]
    exact mul_le_mul (row_scale_price ne) h (by positivity)
      (pow_nonneg (zero_le_one.trans (rowScale_one _ _)) _)
  have w : ((100*(L+1+H)*(I.card:ℝ))*(Fintype.card (RowIdx I ι):ℝ))^e *
        (Fintype.card (RowIdx I ι):ℝ) ≤ (R^6*16)^I.card := by
    rw [mul_pow (R^6) 16,←pow_mul R, Nat.mul_comm 6,pow_mul R]
    refine mul_le_mul ?_ h (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (by positivity) r _).trans
      (pow_le_pow_right₀ (one_le_pow₀ rp) he)
  change _ ≤ ((R^6*16)^4)^I.card
  rw [←pow_mul, Nat.mul_comm 4, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) w _).trans
    (pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ rp)
      (by norm_num))) hd)

theorem row_master (ne : I.Nonempty) (ln : 0 ≤ L) (hn : 0 ≤ H)
    (hj : Fintype.card ι < 4) {e d : ℕ} (he : e ≤ 6) (hd : d ≤ 4)
    (bp : 1 ≤ B) (cn : 0 ≤ C)
    (h : ∀ r, (∑ i, rowEntry Y I j r i ^ e)^d ≤ B*C) :
    (∑ i, rowEnvelope Y I j L H i ^ e)^d ≤ (rowFactor L H * B)^I.card * C := by
  have bn := zero_le_one.trans bp
  simp_rw [rowEnvelope_sum]
  refine (row_sum_bound _ (rowEntry_nn Y I j)
    (by positivity : 0 ≤ 100*(L+1+H)*(I.card:ℝ)) e d h).trans ?_
  rw [←mul_assoc,mul_pow (rowFactor L H) B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (row_exponent ne ln hn hj he hd)
    (le_self_pow₀ bp ne.card_pos.ne') bn
    (pow_nonneg (zero_le_one.trans (rowFactor_one L H)) _)) cn

end HD44.Six.Counts.SparseRank.Tiles
