import HD44.RBlockCostsMark
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)}

open scoped ContDiff
open Steps Tilt.Jet
variable {g : Spec p → ℝ} {z : Spec p}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {a u : ℝ} {r : Fin p} {J : Coord p → ℝ} {nn : ∀ i,0 ≤ J i}

/-- One exponential factor absorbs the branching and the four possible
occurrences of a marked label on each of the four edges. -/
def costPrice (T B : ℝ) := 16 * (4 * (2+T))^4 * B

theorem costPrice_one (tu : 1 ≤ T) (bp : 1 ≤ B) : 1 ≤ costPrice T B := by
  unfold costPrice
  refine one_le_mul_of_one_le_of_one_le ?_ bp
  refine one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ?_)
  linarith

theorem branching_exponential (tu : 1 ≤ T) {c : ℕ} (cp : 0 < c) :
    branching T c ≤ (4 * (2+T))^c := by
  have a : (c:ℝ) ≤ (2:ℝ)^c := by exact_mod_cast (Nat.lt_two_pow_self (n:=c)).le
  have b : (c:ℝ)^2 ≤ (4:ℝ)^c := by
    have e := pow_le_pow_left₀ (Nat.cast_nonneg c) a 2
    rwa [←pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2 = 4 by norm_num] at e
  have o : 1 ≤ (4:ℝ)^c := one_le_pow₀ (by norm_num)
  have tn := zero_le_one.trans tu
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (show 1 ≤ 2+T by linarith) cp.ne') (by positivity : 0 ≤ (4:ℝ)^c))
  unfold branching
  linarith only [mul_le_mul_of_nonneg_right b tn,o]

theorem price_absorb (tu : 1 ≤ T) (bp : 1 ≤ B) (ne : I.Nonempty)
    (ha : 0 ≤ a) (r : Fin p) :
    (1+16*(∑ j ∈ I,pulse r a j)) *
      (branching T I.card ^ 4 * (B^I.card * |diagonal n D q t I|)) ≤
    blockCharge D q t (costPrice T B) (pulse r a) I := by
  have cp := ne.card_pos
  have h : 16 * branching T I.card ^ 4 * B^I.card ≤ costPrice T B ^ I.card := by
    rw [costPrice,mul_pow,mul_pow,←pow_mul,Nat.mul_comm,pow_mul]
    have bn := zero_le_one.trans bp
    have ln := zero_le_one.trans (branching_lb tu I.card)
    have ex := branching_exponential tu cp
    have mx := le_self_pow₀ (show 1 ≤ (16:ℝ) by norm_num) cp.ne'
    gcongr
  have sn := pulse_sum_nn ha I r
  unfold blockCharge
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (abs_nonneg _))
    (add_nonneg zero_le_one sn))
  have bn := zero_le_one.trans bp
  have z : 0 ≤ branching T I.card ^ 4 * (B^I.card * |diagonal n D q t I|) := by positivity
  linarith only [z]

theorem price_center (tu : 1 ≤ T) (sn : 0 ≤ S) (hn : 0 ≤ H) :
    Dsize n p * ((I.card:ℝ)^2 * ((1 + ((2:ℝ)+1)*(4*S)) *
       (branching T I.card ^ 2 * (q^2 / Dsize n p * H)))) ≤
      (1+16*S) * (branching T I.card ^ 4 * H) * q^2 := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have k : (I.card:ℝ)^2 ≤ branching T I.card ^ 2 := by
    have j : (I.card:ℝ)^2 ≤ branching T I.card := by
      unfold branching
      exact (le_mul_of_one_le_right (sq_nonneg _) tu).trans (le_add_of_nonneg_left (by norm_num))
    exact j.trans (le_self_pow₀ (branching_lb tu _) (by decide))
  calc
    _ = (I.card:ℝ)^2 * ((1 + 12*S) * (branching T I.card ^ 2 * (q^2 * H))) := by
      field_simp
      ring_nf
      simp
    _ ≤ branching T I.card ^ 2 * ((1 + 16*S) * (branching T I.card ^ 2 * (q^2 * H))) := by
      gcongr
      norm_num
    _ = _ := by ring

end HD44.Six.Counts.SparseRank.TrialPoly
