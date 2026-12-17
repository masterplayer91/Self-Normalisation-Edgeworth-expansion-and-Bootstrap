import HD44.CubicMGF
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

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {r : Fin d.count} {Q : Fin n → RowLaw p}

variable {d} (sc : d.Scale n P j B)
  (loc : Location n p q T) (ss : |s|=1) (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)

def exceptional (d : Cubic p) (n : ℕ) (B T : ℝ) := {x : Rows n p | ¬d.base x (limit B T)}
theorem exceptional_m (d : Cubic p) (n : ℕ) [NeZero n] (B T : ℝ) :
    MeasurableSet (d.exceptional n B T) := by
  have e : d.exceptional n B T = (⋂ r,{x : Rows n p | |d.value x r| ≤ limit B T})ᶜ := by
    ext x; simp [exceptional,base]
  rw [e]
  exact (MeasurableSet.iInter (fun r =>
    measurableSet_le (d.value_m r).abs measurable_const)).compl

theorem eight (n p : ℕ) [NeZero n] [NeZero p] :
    exp (-8*Dsize n p) ≤ 1/(n:ℝ)^8 := by
  have z := pow_le_pow_left₀ (exp_nonneg _) (exp_saving n p) 4
  rw [←Real.exp_nat_mul,div_pow,one_pow,←pow_mul] at z
  convert z using 2
  push_cast;ring

include sc loc ss std mom in
theorem exception_cost (i k : Fin n) (z : Vec p × Vec p) :
    (indRows (tiltedRows P loc ss j i k z)).real (d.exceptional n B T) ≤ 2/(n:ℝ)^8 := by
  let ν := indRows (tiltedRows P loc ss j i k z)
  let U := fun r => {x : Rows n p | limit B T < |d.value x r|}
  have e : d.exceptional n B T ⊆ ⋃ r,U r := by
    intro x hx
    simp only [exceptional,Set.mem_setOf_eq,base,not_forall,not_le] at hx
    exact Set.mem_iUnion.mpr hx
  have a (r : Fin d.count) : ν.real (U r) ≤ 2 * exp (-(B+8)*Dsize n p) := by
    rw [two_mul]
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
      (one_side sc loc ss std mom i k z r 1 (by norm_num))
      (one_side sc loc ss std mom i k z r (-1) (by norm_num))))
    intro x hx
    change limit B T < |d.value x r| at hx
    simp only [Set.mem_union,Set.mem_setOf_eq,one_mul,neg_mul]
    exact (lt_abs.mp hx).imp le_of_lt le_of_lt
  refine (measureReal_mono e).trans ((measureReal_iUnion_fintype_le U).trans
    ((sum_le_sum (fun r _ => a r)).trans ?_))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right sc.number (by positivity : 0 ≤ 2*exp (-(B+8)*Dsize n p))).trans
  rw [mul_left_comm,←exp_add,show B*Dsize n p + -(B+8)*Dsize n p = -8*Dsize n p by ring]
  exact (mul_le_mul_of_nonneg_left (eight n p) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

include sc in
theorem set_bound (x : Rows n p) (r : Fin d.count) (l : Fin n) (v : Vec p) :
    |d.value (setAt l x v) r| ≤ |d.value x r| + 2*B := by
  have h : d.value (setAt l x v) r = d.value x r + (d.row n r v - d.row n r (x l)) := by
    simpa [diff,setAt] using d.value_inc (x:=x) (y:=setAt l x v) (S:={l})
      (fun a hn => by simp [setAt,show a ≠ l by simpa using hn]) r
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans ?_))
  linarith only [cap sc r v,cap sc r (x l)]

def large (B T : ℝ) := limit B T + 4*B

include sc in
theorem base_frozen (hx : x ∉ d.exceptional n B T) (i k : Fin n) (z : Vec p × Vec p) :
    d.base (frozen i k z x) (large B T) := by
  have h : d.base x (limit B T) := not_not.mp hx
  intro r
  unfold frozen update2 large
  linarith only [set_bound sc x r i z.1,set_bound sc (setAt i x z.1) r k z.2,h r]

end Cubic
end Osc
end HD44.Six
