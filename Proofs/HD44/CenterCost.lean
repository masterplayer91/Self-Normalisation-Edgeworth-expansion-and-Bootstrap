import HD44.ObservedTaylor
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

/-- An empirical slot and a displacement of its deterministic center. -/
def shiftedProduct (P : RowLaw p) (Y : Rows n p) (d : Slot p → ℝ) (v : Quad p) :=
  |∏ u, (Slot.increment P Y (v u) - d (v u))|

theorem fourth_shift (P : RowLaw p) (Y : Rows n p) (v : Quad p) {d : Slot p → ℝ}
    (hd : ∀ s, (d s)^4 ≤ K*goalRate n p) :
    shiftedProduct P Y d v ≤
      8*(∑ u, Slot.increment P Y (v u)^4) + 32*K*goalRate n p := by
  let a := fun u => Slot.increment P Y (v u) - d (v u)
  have h : shiftedProduct P Y d v ≤ ∑ u, a u^4 := by
    change |∏ u, a u| ≤ _
    simp [Fin.prod_univ_succ,Fin.sum_univ_succ]
    simpa only [mul_assoc,add_assoc] using abs4 (a 0) (a 1) (a 2) (a 3)
  have r (u : Fin 4) : a u^4 ≤ 8*(Slot.increment P Y (v u)^4 + K*goalRate n p) := by
    apply (fourth_add _ _).trans
    rw [Even.neg_pow (by decide : Even 4)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hd _)) (by norm_num)
  refine h.trans ((sum_le_sum fun u _ => r u).trans_eq ?_)
  simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast;ring

def shiftMass (K H : ℝ) := (32+32*K)*H

theorem regroup {m : ℕ} (f : Fin m × Fin 4 → ℝ) :
    (∑ i : Fin (m*4), f (finProdFinEquiv.symm i)) =
      ∑ i : Fin m, ∑ u : Fin 4, f (i,u) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm, Fintype.sum_prod_type]

def repeated (v : Quad p) (u : Fin 4) : Quad p := fun _ => v u

theorem repeated_lab (v : Quad p) (k : Fin p) :
    ∑ u, countLab (repeated v u) k = 4 * countLab v k := by
  simp only [countLab,repeated,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  rw [sum_comm]
  change (∑ _i : Fin 4, countLab v k) = 4 * countLab v k
  simp

def shiftedMajorant (U : Majorant ω j H) (hk : 0 ≤ K) :
    Majorant ω j (shiftMass K H) where
  count := U.count*4
  dir i := repeated (U.dir (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  w i := 8*U.w (finProdFinEquiv.symm i).1
  nn i := mul_nonneg (by norm_num) (U.nn _)
  mass := by
    rw [regroup (m:=U.count) (fun i => 8*U.w i.1)]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,Nat.cast_ofNat]
    unfold shiftMass
    linarith only [U.mass,mul_nonneg hk U.pos]
  incidence k := by
    rw [regroup (m:=U.count) (fun i => 8*U.w i.1 * countLab (repeated (U.dir i.1) i.2) k)]
    simp only [←mul_sum,repeated_lab]
    have e : 0 ≤ ω.w k + if k=j then 1 else 0 :=
      add_nonneg (ω.nn _) (by split <;>norm_num)
    have z := U.incidence k
    have r := mul_nonneg hk (mul_nonneg U.pos e)
    simp only [mul_assoc,mul_left_comm (U.w _) (4:ℝ),←mul_sum]
    unfold shiftMass
    linarith only [z,r]

theorem centered_cost (P : RowLaw p) (Y : Rows n p) (U : Majorant ω j H)
    (hk : 0 ≤ K) {d : Slot p → ℝ} (hd : ∀ s, (d s)^4 ≤ K*goalRate n p) :
    ∑ i, U.w i * shiftedProduct P Y d (U.dir i) ≤
      bound4 P Y (shiftedMajorant U hk) + shiftMass K H * goalRate n p := by
  have e (i : Fin U.count) (u) :
      mono4 P Y (repeated (U.dir i) u) = Slot.increment P Y (U.dir i u)^4 := by
    simp [mono4,repeated,abs_of_nonneg (show 0 ≤ Slot.increment P Y (U.dir i u)^4 by positivity)]
  have z := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (fourth_shift P Y (U.dir i) hd) (U.nn i)
  simp only [mul_add,sum_add_distrib,←sum_mul] at z
  refine z.trans (add_le_add ?_ ?_)
  · unfold bound4 shiftedMajorant
    dsimp only
    rw [regroup (m:=U.count) (fun i => 8*U.w i.1 * mono4 P Y (repeated (U.dir i.1) i.2))]
    apply le_of_eq;apply sum_congr rfl;intro i _
    simp only [e,←mul_sum];ring
  · unfold shiftMass
    have g := (goal_pos (n:=n) (p:=p)).le
    linarith only [mul_le_mul_of_nonneg_right U.mass (mul_nonneg hk g),mul_nonneg U.pos g]

end SparseRank
end Counts
end HD44.Six
