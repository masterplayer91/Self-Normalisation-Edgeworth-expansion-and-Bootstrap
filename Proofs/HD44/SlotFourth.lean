import HD44.MultiplierSlots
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

set_option linter.unusedSectionVars false

set_option linter.unusedSectionVars false

open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Finset (Fin p)} {e : Fin p → ℝ} {φ : Sheet p}

open Correction
variable {ξ : Vec n} {j : Fin p} {U : Correction.Faces n p}

def fitSlot (Y : Rows n p) (ξ : Vec n) : Slot p → ℝ
  | .cov j k => noiseSlot Y ξ j k / 34
  | _ => 0

theorem fit_charge (reg : Regular P M Y) (hw : ∀ i, |ξ i| ≤ 4)
    (hz : calm Y M 4 ξ) (s : Slot p) :
    fitSlot Y ξ s ^ 4 ≤ slotC M * (goalRate n p + s.cost Y) := by
  have c (j : Fin p) := cc_nn Y j
  have a : 0 ≤ coeffM M ^4 := by positivity
  have h : 0 ≤ slotC M * (goalRate n p + s.cost Y) :=
    mul_nonneg (by unfold slotC;positivity) (add_nonneg goal_pos.le (sum_nonneg fun _ _ => c _))
  cases s with
  | cov j k =>
    have g := pow_le_pow_left₀ (abs_nonneg _) (noise_slot_bound reg hw hz j k) 4
    rw [Even.pow_abs (by decide : Even 4)] at g
    simp [fitSlot,Slot.cost,Slot.lab,Fin.sum_univ_succ,slotC]
    linarith only [g,fourth_add (Correction.radius M Y j) (Correction.radius M Y k),
      radius_charge reg j,radius_charge reg k,mul_nonneg a (c j),mul_nonneg a (c k)]
  | third _ _ _ => simpa [fitSlot] using h
  | fourth _ _ _ _ => simpa [fitSlot] using h

theorem fit_small (reg : Regular P M Y) (hw : ∀ i, |ξ i| ≤ 4)
    (hz : calm Y M 4 ξ) (s : Slot p) :
    fitSlot Y ξ s ^ 4 ≤ 256 * widthGram n p M 4 ^ 2 := by
  cases s with
  | cov j k =>
    have g := pow_le_pow_left₀ (abs_nonneg _) ((noise_slot_bound reg hw hz j k).trans
      (add_le_add (radius_small reg j) (radius_small reg k))) 4
    rw [Even.pow_abs (by decide : Even 4)] at g
    have nn := (radius_nn reg j).trans (radius_small reg j)
    have t := pow_le_pow_left₀ nn reg.width 2
    simp only [fitSlot]
    linarith only [g,mul_le_mul_of_nonneg_right t (sq_nonneg (widthGram n p M 4)),
      sq_nonneg (widthGram n p M 4)]
  | third _ _ _ => simp [fitSlot];positivity
  | fourth _ _ _ _ => simp [fitSlot];positivity

def fitFourthBill (Y : Rows n p) (ξ : Vec n) (U : Majorant ω j H) :=
   ∑ i,U.w i * |∏ u,fitSlot Y ξ (U.dir i u)|

theorem fit_mono (Y : Rows n p) (ξ : Vec n) (v : Quad p) :
    |∏ u,fitSlot Y ξ (v u)| ≤ ∑ u,fitSlot Y ξ (v u)^4 := by
  simp [Fin.prod_univ_succ,Fin.sum_univ_succ]
  simpa only [mul_assoc,add_assoc] using abs4 (fitSlot Y ξ (v 0))
    (fitSlot Y ξ (v 1)) (fitSlot Y ξ (v 2)) (fitSlot Y ξ (v 3))
theorem fit_bill_small (reg : Regular P M Y) (hw : ∀ i, |ξ i| ≤ 4)
    (hz : calm Y M 4 ξ) (U : Majorant ω j H) :
    fitFourthBill Y ξ U ≤ 1024*H * widthGram n p M 4 ^2 := by
  have b (v : Quad p) : |∏ u,fitSlot Y ξ (v u)| ≤ 1024 * widthGram n p M 4 ^2 := by
    apply (fit_mono Y ξ v).trans
    have h := sum_le_sum (s:=univ) fun u _ => fit_small reg hw hz (v u)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
    linarith only [h]
  have v := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (b (U.dir i)) (U.nn i)
  rw [←sum_mul] at v
  unfold fitFourthBill
  linarith only [v,mul_le_mul_of_nonneg_right U.mass (sq_nonneg (widthGram n p M 4))]

theorem fit_bill_charge (reg : Regular P M Y) (hw : ∀ i, |ξ i| ≤ 4)
    (hz : calm Y M 4 ξ) (U : Majorant ω j H) :
    fitFourthBill Y ξ U ≤ 4*H*slotC M * (budget n 0 ω Y + columnCost Y j) := by
  have h (v : Quad p) :
      |∏ u,fitSlot Y ξ (v u)| ≤ slotC M * (4*goalRate n p + ∑ u,(v u).cost Y) := by
    apply (fit_mono Y ξ v).trans
    have a := sum_le_sum (s:=univ) fun u _ => fit_charge reg hw hz (v u)
    simpa only [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat] using a
  have z := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h (U.dir i)) (U.nn i)
  have pr (i : Fin U.count) (v : ℝ) (w : ℝ) :
      U.w i * (slotC M * (v+w)) = slotC M * (U.w i*v+U.w i*w) := by ring
  simp_rw [pr,←mul_sum,sum_add_distrib,←sum_mul] at z
  have gp := (goal_pos (n:=n) (p:=p)).le
  have sl : 0 ≤ slotC M := by unfold slotC; positivity
  have w := sum_nonneg (s:=univ) fun k _ => mul_nonneg (ω.nn k) (cc_nn Y k)
  have v := mul_le_mul_of_nonneg_right U.mass gp
  have a := incidence_sum U Y
  unfold fitFourthBill
  rw [price_id]
  linarith only [z, mul_le_mul_of_nonneg_left a sl, mul_le_mul_of_nonneg_left v sl,
    mul_nonneg (mul_nonneg U.pos sl) (add_nonneg w (cc_nn Y j))]


end SparseRank
end Counts
end HD44.Six
