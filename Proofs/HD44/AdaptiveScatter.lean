import HD44.GaussianHits
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

/-- The truncation depth depends on the accuracy, avoiding any extra
log n factor in the product of block size and scatter error. -/
def order (n p : ℕ) :=
  let l := ⌈logInv n p⌉₊
  if Odd l then l else l+1

omit [NeZero p] [NeZero n] in
theorem odd_order (n p : ℕ) : Odd (order n p) := by
  unfold order
  dsimp only
  split
  · assumption
  · rename_i h
    obtain ⟨k,hk⟩ := (Nat.even_or_odd ⌈logInv n p⌉₊).resolve_right h
    exact ⟨k,by omega⟩

omit [NeZero p] [NeZero n] in
theorem order_bounds (n p : ℕ) :
    ⌈logInv n p⌉₊ ≤ order n p ∧ order n p ≤ ⌈logInv n p⌉₊+1 := by
  unfold order
  dsimp only
  split <;> omega

def radius (M : ℝ) := 3 * slack M
def threshold (M κ : ℝ) :=
  min ((min (exp (-1)) ((4+2*M)⁻¹))^4)
    (min ((exp (2*radius M/κ)^2)⁻¹) (exp (-(slack M/(1/2)))^4))

theorem threshold_pos (mn : 0 ≤ M) (κ : ℝ) : 0 < threshold M κ := by
  unfold threshold; positivity

structure Regime (n p : ℕ) (M κ : ℝ) : Prop where
  small : goalRate n p < 1
  large : 1 ≤ logInv n p
  cap : widthGram n p M 4 ≤ 1/2
  patchable : 2 * radius M ≤ κ * Dsize n p

theorem regime (mn : 0 ≤ M) (kp : 0 < κ) (h : goalRate n p < threshold M κ) :
    Regime n p M κ := by
  obtain ⟨r,rs⟩ := lt_min_iff.mp h
  obtain ⟨rl,rw⟩ := lt_min_iff.mp rs
  have s := smallness mn r
  refine ⟨s.1,s.2.2,width_small mn (by norm_num) rw,?_⟩
  rw [mul_comm κ]
  exact (div_le_iff₀ kp).mp (Osc.size_of_rate rl)

omit [NeZero p] [NeZero n] in
theorem Regime.pos (r : Regime n p M κ) : 0 < order n p := by
  exact (Nat.ceil_pos.mpr (zero_lt_one.trans_le r.large)).trans_le (order_bounds n p).1

theorem order_rate : 1 ≤ goalRate n p * (exp 4)^(order n p) := by
  rw [←exp_nat_mul,←rate_eq,←Real.exp_log (eps_pos (n:=n) (p:=p)),←exp_nat_mul,←exp_add]
  apply one_le_exp_iff.mpr
  have c : logInv n p ≤ (order n p:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (order_bounds n p).1)
  unfold logInv at c
  push_cast
  linarith

theorem order_width (mn : 0 ≤ M) (lg : 1 ≤ logInv n p) :
    (order n p : ℝ) * widthGram n p M 4 ≤ radius M := by
  have lp := zero_lt_one.trans_le lg
  have ep := eps_pos (n:=n) (p:=p)
  have h : logInv n p * eps n p ≤ 1 := by
    rw [←le_div_iff₀ ep,one_div,←Real.exp_log ep,←Real.exp_neg]
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (logInv n p))
  have b : (order n p : ℝ) ≤ 3 * logInv n p := by
    have u := Nat.cast_le (α:=ℝ) |>.mpr (order_bounds n p).2
    push_cast at u
    linarith only [u,Nat.ceil_lt_add_one lp.le,lg]
  have g : logInv n p * widthGram n p M 4 ≤ slack M := by
    rw [widthGram,mul_add,mul_div_cancel₀ _ lp.ne',mul_left_comm,slack]
    exact add_le_add (mul_le_of_le_one_right (by positivity) h) le_rfl
  have wn : 0 ≤ widthGram n p M 4 := by unfold widthGram; positivity
  exact (mul_le_mul_of_nonneg_right b wn).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left g (by norm_num))

def scatter (Y : Rows n p) : Mat p := fun i j => gram Y i j / n

theorem scatter_chart (mn : 0 ≤ M) (r : Regime n p M κ) (cl : closeGram P M 4 Y)
    (bound : I.card ≤ order n p) :
    Chart P (patch P (scatter Y) I) I (Dsize n p) (radius M) := by
  have d := zero_le_one.trans (size_lb (n:=n) (p:=p))
  have rn : 0 ≤ radius M := by unfold radius slack; positivity
  constructor
  · ext i j
    have e : scatter Y j i = scatter Y i j := by
      unfold scatter gram; simp only [mul_comm]
    simp only [Matrix.conjTranspose_apply,star_trivial,patch,e,corr_symm P j i,and_comm (a:=j ∈ I)]
  intro i j
  constructor
  · intro h; simp [patch,h]
  unfold patch
  split
  · rw [mul_assoc]
    exact (mul_le_mul (Nat.cast_le.mpr bound) (cl i j) (by positivity) (by positivity)).trans
      (order_width mn r.large)
  · simpa using rn

theorem Regime.valid (r : Regime n p M κ) (std : standardRows P) (cl : closeGram P M 4 Y) :
    safe Y := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact fun j => ne_of_gt (lt_of_lt_of_le (by positivity) (norm_lower std cl r.cap j))

theorem margin_lower (std : standardRows P) (cl : closeGram P M 4 Y) (r : Regime n p M κ)
    (loc : Location n p q T) (qu : q ≤ u) (j : Fin p) :
    q - √T / √(Dsize n p) ≤ marginAt Y u j := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let f := columnNorm Y j / √(n:ℝ)
  have fn : 0 ≤ f := by unfold f columnNorm; positivity
  have fs : f^2 = gram Y j j / n := by
    unfold f columnNorm gram
    rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt np.le]
    simp [sq]
  have g := (cl j j).trans r.cap
  rw [(std j).2,←fs] at g
  have z : (1 - f)*Dsize n p ≤ 1 := by
    by_cases fl : 1 ≤ f
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr fl) dp.le).trans zero_le_one
    have le : 1 - f ≤ |f^2 - 1| := by
      nlinarith [neg_le_abs (f^2-1),mul_nonneg fn (sub_nonneg.mpr (le_of_not_ge fl))]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left le dp.le).trans (g.trans (by norm_num))
  have ql : q ≤ √T * √(Dsize n p) := by
    rw [←Real.sqrt_mul (zero_le_one.trans loc.Ap)]
    exact (Real.le_sqrt_of_sq_le loc.up)
  have e : q / Dsize n p ≤ √T / √(Dsize n p) := by
    rw [div_le_div_iff₀ dp (Real.sqrt_pos.mpr dp)]
    exact (mul_le_mul_of_nonneg_right ql (Real.sqrt_nonneg _)).trans_eq
      (by rw [mul_assoc,Real.mul_self_sqrt dp.le])
  have e' : q * (1-f) ≤ q / Dsize n p := by
    rw [le_div_iff₀ dp,mul_assoc]; exact mul_le_of_le_one_right loc.sp.le z
  change _ ≤ u * f
  linarith only [e',e,mul_le_mul_of_nonneg_right qu fn]

end SparseRank
end Counts
end HD44.Six
