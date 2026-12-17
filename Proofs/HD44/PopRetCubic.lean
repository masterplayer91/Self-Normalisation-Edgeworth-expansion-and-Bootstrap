import HD44.PopRetPhase
import HD44.Interactions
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

abbrev Triple (m : ℕ) := Fin m × Fin m × Fin m

def rowScale (n p k : ℕ) := √(k:ℝ)*mu n p^2
def moveCost (n p k m : ℕ) := (m:ℝ)*rowScale n p k

/-- Normalization is common to all active rows, signs and coordinates.
The zero extension allows the interaction estimate to use pointwise bounds. -/
def unitRow (n : ℕ) (F : Fin p → Cubic p) (I : Finset (Fin p)) (J : ℝ)
    (j : Fin p) (r : Fin (F j).count) (x : Vec p) :=
  (retained n F I J).indicator
    (fun y => (F j).row n r y / rowScale n p I.card) x

theorem unit_meas (n : ℕ) [NeZero n] (F : Fin p → Cubic p) (I : Finset (Fin p)) (J : ℝ)
    (j : Fin p) (r : Fin (F j).count) :
    Measurable (unitRow n F I J j r) :=
  (((F j).row_m n r).div_const _).indicator (retained_meas ..)

theorem scale_pos (ine : I.Nonempty) : 0 < rowScale n p I.card := by
  have kp : 0 < (I.card:ℝ) := by exact_mod_cast ine.card_pos
  have mp := mu_pos (n:=n) (p:=p)
  unfold rowScale;positivity

theorem unit_charge (jp : 0 < J) {j : Fin p} (hj : j ∈ I) (x : Vec p) :
    ∑ r, |(F j).w r| * |unitRow n F I J j r x|^3 ≤ J := by
  by_cases hx : x ∈ retained n F I J
  · have cap := retained_gate hx hj
    have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨j,hj⟩
    have ap := scale_pos (n:=n) (show I.Nonempty from ⟨j,hj⟩)
    simp only [unitRow,Set.indicator_of_mem hx,abs_div,abs_of_pos ap,div_pow,
      ←mul_div_assoc,←Finset.sum_div]
    refine (div_le_iff₀ (by positivity)).mpr (le_trans cap ?_)
    have h : (I.card:ℝ) ≤ (√(I.card:ℝ))^3 := by
      have e := pow_le_pow_right₀ (Real.one_le_sqrt.mpr kp) (show 2 ≤ 3 by decide)
      rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at e
    rw [rowScale,mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h jp.le) (by positivity)
  · simp [unitRow,hx,jp.le]

def major (A B J : ℝ) := 8 * (27*A*B^3 + J)
theorem mix_charge (jp : 0 < J) (bn : 0 ≤ B) (pn : 0 ≤ r) (pu : r ≤ 3)
    (an : 0 ≤ a) (au : a ≤ 1)
    (norm : ∀ j,(F j).Normalized n P A) (base : ∀ j i,|V j i| ≤ B)
    {j : Fin p} (hj : j ∈ I) (x : Vec p) :
    ∑ i, |(F j).w i| * |r*V j i+a*unitRow n F I J j i x|^3 ≤ major A B J := by
  have q (v u : ℝ) (vb : |v| ≤ B) :
      |r*v+a*u|^3 ≤ 8 * (27*B^3+|u|^3) := by
    have l : |r*v+a*u| ≤ 2*max (3*B) |u| := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg pn,abs_of_nonneg an]
      linarith only [mul_le_mul pu vb (abs_nonneg _) (by norm_num),
        mul_le_of_le_one_left (abs_nonneg u) au,le_max_left (3*B) |u|,le_max_right (3*B) |u|]
    have h := pow_le_pow_left₀ (abs_nonneg _) l 3
    rcases max_choice (3*B) |u| with w|w <;> rw [w] at h <;>
      linarith only [h,pow_nonneg bn 3,pow_nonneg (abs_nonneg u) 3]
  have u := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (q (V j i) (unitRow n F I J j i x) (base j i)) (abs_nonneg ((F j).w i))
  simp only [mul_left_comm |(F j).w _| (8:ℝ),mul_add,sum_add_distrib,
    ←mul_sum,←sum_mul] at u
  unfold major
  linarith only [u,unit_charge (F:=F) (n:=n) jp hj x,
    mul_le_mul_of_nonneg_right (norm j).total (pow_nonneg bn 3)]

end Osc.Retain
end HD44.Six
