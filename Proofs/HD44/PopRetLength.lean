import HD44.PopRetDecay
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}


def length (n p k : ℕ) (C t : ℝ) :=
  ⌈C/2*k*Dsize n p / min 1 (t^2/n)⌉₊

theorem lower_size (cp : 0 < c) (cn : 2 ≤ C) (kp : 1 ≤ (k:ℝ)) (du : 2 ≤ Dsize n p)
    (cut : C ≤ c^2*Dsize n p) (size : C*(k:ℝ)^3*Dsize n p^2 ≤ n)
    (lo : c*√(k:ℝ)*(√(Dsize n p))^3 ≤ |t|) :
    1 ≤ |t| ∧ 2*(C*k*Dsize n p) ≤ (n:ℝ)*min 1 (t^2/n) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have u : 1 ≤ Dsize n p := by linarith
  have kp' := zero_lt_one.trans_le kp
  have dp := zero_lt_one.trans_le u
  have cp' : 0 < C := by linarith
  have ts := pow_le_pow_left₀ (by positivity) lo 2
  rw [mul_pow,mul_pow,Real.sq_sqrt kp'.le,←pow_mul,mul_comm (3:ℕ),
    pow_mul,Real.sq_sqrt dp.le,sq_abs] at ts
  have l := mul_le_mul_of_nonneg_right du (show 0 ≤ C*k*Dsize n p by positivity)
  have pu : 2*(C*k*Dsize n p) ≤ t^2 := by
    linarith only [l,ts,mul_le_mul_of_nonneg_right cut
      (show 0 ≤ (k:ℝ)*Dsize n p^2 by positivity)]
  constructor
  · have kd := one_le_mul_of_one_le_of_one_le kp u
    have q := mul_le_mul cn kd (by norm_num) cp'.le
    apply le_of_sq_le_sq _ (abs_nonneg t)
    rw [sq_abs]
    linarith only [q,pu]
  rw [mul_min_of_nonneg _ _ np.le,mul_one,mul_div_cancel₀ _ np.ne']
  refine le_min ?_ pu
  have v : (k:ℝ) ≤ (k:ℝ)^3 := le_self_pow₀ kp (by decide)
  linarith only [l,size,mul_le_mul_of_nonneg_right v (show 0 ≤ C*Dsize n p^2 by positivity)]

theorem choose_length (cn : 2 ≤ C) (kp : 1 ≤ (k:ℝ))
    (room : 2*(C*k*Dsize n p) ≤ (n:ℝ)*min 1 (t^2/n)) :
    length n p k C t + 2 ≤ n ∧
    C/2*k*Dsize n p ≤ length n p k C t ∧
    ∀ m : ℕ, length n p k C t ≤ 2*m → m ≤ length n p k C t →
      0 < m ∧ C/4*k*Dsize n p ≤ (m:ℝ)*min 1 (t^2/n) ∧
      (m:ℝ)*min 1 (t^2/n) ≤ C*k*Dsize n p := by
  let f := min 1 (t^2/n)
  let h := length n p k C t
  have dx := size_lb (n:=n) (p:=p)
  have cp : 0 < C := by linarith
  have cd := mul_le_mul cn (one_le_mul_of_one_le_of_one_le kp dx) (by norm_num) cp.le
  have pd : 2 ≤ C*k*Dsize n p := by linarith only [cd]
  have fp : 0 < f := pos_of_mul_pos_right (show 0 < (n:ℝ)*f from
    lt_of_lt_of_le (by linarith only [pd]) room) (Nat.cast_nonneg _)
  have fu : f ≤ 1 := min_le_left _ _
  let u := C/2*k*Dsize n p
  have up : 0 < u := by unfold u;positivity
  have lb : u ≤ (h:ℝ)*f := (div_le_iff₀ fp).mp (Nat.le_ceil _)
  have hi : (h:ℝ)-1 ≤ u/f := sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one
    (div_nonneg up.le fp.le)).le
  have ub : (h:ℝ)*f ≤ C*k*Dsize n p := by
    have hi' := (le_div_iff₀ fp).mp hi
    unfold u at hi'
    linarith only [hi',pd,fu]
  have b : (h:ℝ)+2 ≤ n := by
    apply le_of_mul_le_mul_right _ fp
    change _ ≤ (n:ℝ)*f at room
    linarith only [ub,room,fu,pd]
  have l : u ≤ (h:ℝ) := lb.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) fu)
  refine ⟨by exact_mod_cast b,l,?_⟩
  intro m low high
  have l' : (h:ℝ) ≤ 2*m := by exact_mod_cast low
  have h' : (m:ℝ) ≤ h := by exact_mod_cast high
  refine ⟨by exact_mod_cast (show 0 < (m:ℝ) by linarith only [up,l,l']),?_,
    (mul_le_mul_of_nonneg_right h' fp.le).trans ub⟩
  unfold u at lb
  change _ ≤ (m:ℝ)*f
  linarith only [lb,mul_le_mul_of_nonneg_right l' fp.le]

end Osc.Retain
end HD44.Six
