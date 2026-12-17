import HD44.WXGaussianDef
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

def growthPrice (A B : ℝ) := 5 * ((max 1 A * 2)^3 * B)

theorem growthPrice_one (A : ℝ) (bp : 1 ≤ B) : 1 ≤ growthPrice A B :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by norm_num))) bp)

theorem growth_mass (ne : I.Nonempty) (rp : 1 ≤ R) (z : TrialPoly.Term p → ℂ)
    (mass : ∑ i, ‖z i‖ ≤ A * (I.card:ℝ) * R) {l : ℕ} (hl : l < 4) :
    (∑ i, ‖z i‖)^l ≤ ((max 1 A * 2)^3)^I.card * R^3 := by
  have kp : (I.card:ℝ) ≤ 2^I.card := by exact_mod_cast Nat.lt_two_pow_self.le
  have ap : 1 ≤ max 1 A := le_max_left _ _
  have h : ∑ i, ‖z i‖ ≤ (max 1 A * 2)^I.card * R := by
    rw [mul_pow]
    refine mass.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans rp))
    exact mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ ap ne.card_pos.ne')) kp
      (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans ap) _)
  have h1 : 1 ≤ (max 1 A * 2)^I.card * R :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀
      (one_le_mul_of_one_le_of_one_le ap (by norm_num))) rp
  refine ((pow_le_pow_left₀ (sum_nonneg fun i _ => norm_nonneg _) h _).trans
    (pow_le_pow_right₀ h1 (by omega : l ≤ 3))).trans_eq ?_
  rw [mul_pow,←pow_mul, Nat.mul_comm _ 3,pow_mul]

theorem growth_layer (ne : I.Nonempty) (rp : 1 ≤ R) (bp : 1 ≤ B)
    (z : TrialPoly.Term p → ℂ) (mass : ∑ i, ‖z i‖ ≤ A * (I.card:ℝ) * R)
    (approx : (l : ℕ) → (Fin l → TrialPoly.Term p) → ℂ)
    (l : ℕ) (hl : l < 4)
    (word : ∀ f : Fin l → TrialPoly.Term p, Fintype.card (MarkLF.wordSlots faceDegree f) < 4 →
      ‖approx l f‖ ≤ B^I.card * R^6) :
    ‖(∑ f,contractedWord z approx l f)/(l.factorial:ℂ)‖ ≤
      ((max 1 A * 2)^3 * B)^I.card * R^9 := by
  have bn := zero_le_one.trans bp
  have rn := zero_le_one.trans rp
  rw [norm_div,Complex.norm_natCast]
  have fp : 1 ≤ (l.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos l
  refine (div_le_self (norm_nonneg _) fp).trans ((norm_sum_le ..).trans ?_)
  have h (f : Fin l → TrialPoly.Term p) :
      ‖contractedWord z approx l f‖ ≤ (∏ i, ‖z (f i)‖) * (B^I.card * R^6) := by
    unfold contractedWord
    split
    · rename_i lim
      rw [norm_mul,norm_prod]
      exact mul_le_mul_of_nonneg_left (word f lim) (prod_nonneg fun _ _ => norm_nonneg _)
    · rw [norm_zero]; positivity
  refine (sum_le_sum fun f _ => h f).trans ?_
  rw [←sum_mul,←Fintype.prod_sum (fun (_ : Fin l) i => ‖z i‖),prod_const,card_univ,
    Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (growth_mass ne rp z mass hl)
    (by positivity : 0 ≤ B^I.card * R^6)).trans_eq ?_
  rw [mul_pow _ B I.card]
  ring

end HD44.Six.Counts.SparseRank.Tiles
