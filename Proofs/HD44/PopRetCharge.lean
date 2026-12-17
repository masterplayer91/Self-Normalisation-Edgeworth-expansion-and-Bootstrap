import HD44.PopRetBands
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


def charge (C c H : ℝ) := C^2/c^3 + C^2*H
def toll (C c H A B J L : ℝ) := intCost * ((L+1+charge C c H)*(3*major A B J))

theorem motion (cp : 0 < c) (cn : 0 ≤ C) (hn : 0 ≤ H)
    (kp : 1 ≤ (k:ℝ)) (kx : (k:ℝ) ≤ Dsize n p)
    (cut : C ≤ c^2*√(Dsize n p)) (size : C*(k:ℝ)^3*Dsize n p^2 ≤ n)
    (lo : c*√(k:ℝ)*(√(Dsize n p))^3 ≤ |t|)
    (hi : |t| *(√(k:ℝ))^7*(√(Dsize n p))^9 ≤ H*(n:ℝ)^2)
    (rows : (m:ℝ)*min 1 (t^2/n) ≤ C*k*Dsize n p) :
    moveCost n p k m ≤ 1 ∧
    |t| *moveCost n p k m ^2 * √(k:ℝ) ≤ charge C c H*k*√(Dsize n p) := by
  have k1 : 1 ≤ √(k:ℝ) := Real.one_le_sqrt.mpr kp
  have sk := Real.sqrt_le_sqrt kx
  have dk : 0 < Dsize n p := zero_lt_one.trans_le (kp.trans kx)
  have yp : 0 < |t| := (by positivity : 0 < c*√(k:ℝ)*(√(Dsize n p))^3).trans_le lo
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have an : 0 ≤ moveCost n p k m := by unfold moveCost rowScale; positivity
  have ms := mu_sq (n:=n) (p:=p)
  have h1 := Real.sq_sqrt dk.le
  have h2 := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)
  rcases le_total (t^2/(n:ℝ)) 1 with h|h
  · rw [min_eq_right h,←mul_div_assoc,div_le_iff₀ np] at rows
    have eu : moveCost n p k m*|t|^2 ≤ C*(√(k:ℝ))^3*(√(Dsize n p))^4 := by
      unfold moveCost rowScale
      rw [sq_abs,show (4:ℕ) = 2*2 by decide,pow_mul _ 2 2,h1,pow_succ (√(k:ℝ)) 2,h2]
      have v := mul_le_mul_of_nonneg_right rows
        (show 0 ≤ √(k:ℝ)*mu n p ^2 by positivity)
      linarith only [v,congrArg (fun w => C*k*Dsize n p*√(k:ℝ)*w) ms]
    obtain ⟨a1,a2⟩ := below_root cp cn k1 sk yp an cut lo eu
    rw [h2] at a2
    exact ⟨a1,a2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ C^2*H)) (by positivity)) (by positivity))⟩
  · rw [min_eq_left h,mul_one] at rows
    have eu : moveCost n p k m*n ≤ C*(√(k:ℝ))^3*(√(Dsize n p))^4 := by
      unfold moveCost rowScale
      rw [show (4:ℕ) = 2*2 by decide,pow_mul _ 2 2,h1,pow_succ (√(k:ℝ)) 2,h2]
      have v := mul_le_mul_of_nonneg_right rows
        (show 0 ≤ √(k:ℝ)*Dsize n p by positivity)
      linarith only [v,congrArg (fun w => (m:ℝ)*√(k:ℝ)*w) ms]
    have v : C*(√(k:ℝ))^6*(√(Dsize n p))^4 ≤ n := by
      rw [show (6:ℕ) = 2*3 by decide,pow_mul _ 2 3,h2,
        show (4:ℕ) = 2*2 by decide,pow_mul _ 2 2,h1]
      exact size
    obtain ⟨a1,a2⟩ := above_root cn k1 sk yp an np hn v hi eu
    rw [h2] at a2
    exact ⟨a1,a2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ C^2/c^3)) (by positivity)) (by positivity))⟩

end Osc.Retain
end HD44.Six
