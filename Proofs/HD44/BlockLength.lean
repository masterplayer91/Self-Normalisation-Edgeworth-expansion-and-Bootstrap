import HD44.PhysicalCore
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

theorem size_of_rate (h : goalRate n p < (exp A ^ 2)⁻¹) : A ≤ Dsize n p := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp := size_lb (n:=n) (p:=p)
  have d6 := one_le_pow₀ (n:=6) dp
  have z : exp A ≤ n := by
    by_contra! b
    have y := one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)^2)
      (pow_le_pow_left₀ np.le b.le 2)
    rw [←one_div] at h
    exact (not_le.mpr h) (y.trans (div_le_div_of_nonneg_right d6 (by positivity)))
  unfold Dsize; linarith [log_natCast_nonneg p, (le_log_iff_exp_le np).mpr z]

theorem n_scales (h : goalRate n p ≤ 1) : Dsize n p ^ 2 ≤ n := by
  have d := size_lb (n:=n) (p:=p)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [goalRate,div_le_iff₀ (by positivity),one_mul] at h
  have g := (pow_le_pow_right₀ d (by decide : 4 ≤ 6)).trans h
  nlinarith

def mult (b ρ T : ℝ) := 16 / speed b ρ T + 1
def frac (n : ℕ) (t : ℝ) := min 1 (t^2/n)

theorem frac_lb (r : goalRate n p ≤ 1) (lo : Dsize n p < |t|) :
    Dsize n p ^ 2 ≤ n * frac n t := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold frac
  rw [mul_min_of_nonneg _ _ np.le, mul_one,mul_div_cancel₀ _ np.ne']
  refine le_min (n_scales r) ?_
  have d := zero_le_one.trans (size_lb (n:=n) (p:=p))
  exact (pow_le_pow_left₀ d lo.le 2).trans (sq_abs t).le

def blockLength (n p : ℕ) (b ρ T t : ℝ) :=
  ⌈(16 / speed b ρ T) * Dsize n p / frac n t⌉₊

theorem length_bounds (bp : 0 < b) (ru : ρ < 1) (r : goalRate n p ≤ 1)
    (lo : Dsize n p < |t|) :
    4*Dsize n p ≤ speedAt n b ρ T t/4 * blockLength n p b ρ T t ∧
    (blockLength n p b ρ T t : ℝ)*frac n t ≤ mult b ρ T * Dsize n p := by
  have d := size_lb (n:=n) (p:=p)
  have dp := zero_lt_one.trans_le d
  have cp := speed_pos T bp ru
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have fp : 0 < frac n t := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) (frac_lb r lo)) np.le
  let u := 16/speed b ρ T * Dsize n p
  have up : 0 ≤ u := by unfold u;positivity
  have x : u ≤ (blockLength n p b ρ T t : ℝ) * frac n t :=
    (div_le_iff₀ fp).mp (Nat.le_ceil (u/frac n t))
  have y : (blockLength n p b ρ T t : ℝ) - 1 ≤ u/frac n t :=
    sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_nonneg up fp.le)).le
  constructor
  · change 4*_ ≤ speed b ρ T * frac n t /4 * _
    have eq : speed b ρ T * u = 16*Dsize n p := by unfold u;field_simp
    linarith only [eq,mul_le_mul_of_nonneg_left x cp.le]
  · change _ ≤ (16/speed b ρ T+1)*Dsize n p
    have eu : (16/speed b ρ T+1)*Dsize n p = u+Dsize n p := by unfold u;ring
    linarith only [eu,(le_div_iff₀ fp).mp y,show frac n t ≤ 1 from min_le_left _ _,d]

theorem choose_block (bp : 0 < b) (ru : ρ < 1) (r : goalRate n p ≤ 1)
    (lo : Dsize n p < |t|) (wide : mult b ρ T + 2 ≤ Dsize n p)
    (i k : Fin n) :
    ∃ S : Finset (Fin n), i ∉ S ∧ k ∉ S ∧ S.card = blockLength n p b ρ T t := by
  have d := size_lb (n:=n) (p:=p)
  have g : (blockLength n p b ρ T t : ℝ) + 2 ≤ (n:ℝ) := by
    by_contra! h
    have y : 0 ≤ frac n t := by unfold frac;positivity
    have u : frac n t ≤ 1 := min_le_left _ _
    have v := (length_bounds (T:=T) bp ru r lo).2
    have w := mul_le_mul_of_nonneg_right wide (zero_le_one.trans d)
    have e : 0 < frac n t := pos_of_mul_pos_right
      (lt_of_lt_of_le (by have := zero_lt_one.trans_le d; positivity) (frac_lb r lo)) (Nat.cast_nonneg _)
    linarith only [v,w,d,u,frac_lb r lo,mul_lt_mul_of_pos_right h e]
  have y : blockLength n p b ρ T t + 2 ≤ n := by exact_mod_cast g
  have a : blockLength n p b ρ T t ≤ (univ \ ({i,k} : Finset (Fin n))).card := by
    apply le_trans _ (le_card_sdiff _ _)
    have l : ({i,k} : Finset (Fin n)).card ≤ 2 := by
      simpa using card_insert_le i ({k} : Finset (Fin n))
    rw [card_univ,Fintype.card_fin];omega
  obtain ⟨S,h,z⟩ := exists_subset_card_eq a
  exact ⟨S, fun y => (mem_sdiff.mp (h y)).2 (by simp),fun y => (mem_sdiff.mp (h y)).2 (by simp),z⟩
end Osc
end HD44.Six
