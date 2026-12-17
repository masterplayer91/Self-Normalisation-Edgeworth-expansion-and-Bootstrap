import HD44.UBase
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

theorem price_five {X Z U Y V E : ℝ} (w : 1 ≤ X) (zn : 0 ≤ Z)
    (z : Z ≤ exp (C*X)) (v : V ≤ exp X) (vn : 0 ≤ V)
    (ae : G+C+6 ≤ E)
    (small : U ≤ exp (-E*X)) (edge : Y ≤ exp (-E*X))
    {D : ℝ} (rare : D ≤ exp (-E*X)) :
    Z * (exp (-E*X) + V * (U + D + Y) + V * D) ≤ exp (-G*X) := by
  let a := exp (-E*X)
  have ap : 0 ≤ a := (exp_pos _).le
  have one := Real.one_le_exp (zero_le_one.trans w)
  have s₁ : V * (U + D + Y) ≤ exp X * (a + a + a) :=
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add small rare) edge) vn).trans
      (mul_le_mul_of_nonneg_right v (by positivity))
  have s₂ : V * D ≤ exp X * a :=
    (mul_le_mul_of_nonneg_left rare vn).trans (mul_le_mul_of_nonneg_right v ap)
  have s₃ := le_mul_of_one_le_left ap one
  calc
    _ ≤ Z * (5 * (exp X * a)) :=
      mul_le_mul_of_nonneg_left (by change a + _ + _ ≤ _;linarith only [s₁,s₂,s₃]) zn
    _ ≤ exp (C*X) * (exp (5*X) * (exp X * a)) :=
      mul_le_mul z (mul_le_mul_of_nonneg_right
        (by linarith only [w,Real.add_one_le_exp (5*X)]) (by positivity))
        (by positivity) (exp_pos _).le
    _ ≤ _ := by
      unfold a
      rw [←exp_add,←exp_add,←exp_add]
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right ae (zero_le_one.trans w)]

theorem chart_envelope (n p k : ℕ) [NeZero n] [NeZero p]
    (rate : goalRate n p < (exp ((L+1)*(3*major A B J)) ^ 2)⁻¹) :
    envelope A B J L k ≤ exp ((k:ℝ)*Dsize n p) := by
  rw [envelope,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (size_of_rate rate) (Nat.cast_nonneg (α:=ℝ) k)]

theorem preliminary {h k : ℕ} {G C : ℝ} (cl : 16*G ≤ C)
    (ac : C/2*k*Dsize n p ≤ h) : exp (-(h:ℝ)/8) ≤ exp (-G*((k:ℝ)*Dsize n p)) := by
  apply exp_le_exp.mpr
  have dp := zero_le_one.trans (size_lb (n:=n) (p:=p))
  linarith only [ac,mul_le_mul_of_nonneg_right cl (show (0:ℝ) ≤ k*Dsize n p by positivity)]

theorem shell_price (bp : 0 < b) (ru : ρ < 1) (G : ℝ) :
    ∃ C : ℝ, 2 ≤ C ∧ 16*G ≤ C ∧ G+1 ≤ C/4*(lossRate b ρ 1/8) := by
  let C := max 2 (max (16*G) (4*(G+1)/(lossRate b ρ 1/8)))
  have lp := loss_pos 1 bp ru
  refine ⟨C,le_max_left ..,(le_max_left ..).trans (le_max_right ..),?_⟩
  have e : 4*(G+1) ≤ C*(lossRate b ρ 1/8) :=
    (div_le_iff₀ (by positivity)).mp ((le_max_right ..).trans (le_max_right ..))
  linarith only [e]
end Osc.Retain
end HD44.Six
