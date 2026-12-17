import HD44.PolyQuantile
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

def requiredWidth (M K T κ A H J : ℝ) :=
  HD44.Six.scale J 1 + 4 + shifts M K T κ J 1 + polyFee A H K T

def TrialFaces (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (F : Mat p)
    (q a M K T κ A H J L V : ℝ) :=
  let c := coeffAt ν (jetH q a) (jetG q a) Y
  let d := HD44.Six.scale J 1 * V
  let z := fee M K T κ * goalRate n p
  |c| ≤ J*√V ∧
  Nonempty (RunPoly ν Y F q a (a-c-L*V+d+z) A H T κ V 1) ∧
  Nonempty (RunPoly ν Y F q a (a-c+L*V-d-z) A H T κ V (-1))

theorem poly_interval (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (cst : Constants η J 1 L δ) (ac : a ∈ Set.Icc η (1-η))
    (ap : 2 ≤ A) (fl : fee M K T κ ≤ L) (room : requiredWidth M K T κ A H J < L)
    (ok : good P M 1 δ ω Y) (cost : ∀ j, expenses F q A j ≤ ω.w j)
    (cmp : compares Y η (HD44.Six.scale J 1 * budget n 0 ω Y))
    (hv : ν = W₁ ∨ ν = W₂) (data : TrialFaces ν Y F q a M K T κ A H J L (budget n 0 ω Y)) :
    |runQuantile ν Y a - (a - coeffAt ν (jetH q a) (jetG q a) Y)| ≤ L*budget n 0 ω Y := by
  let V := budget n 0 ω Y
  let c := coeffAt ν (jetH q a) (jetG q a) Y
  let d := HD44.Six.scale J 1 * V
  have vp : 0 < V := budget_pos le_rfl _ _
  have rv := rate_le Y ω
  have sum : ∑ j, expenses F q A j * columnCost Y j ≤ V := by
    unfold V
    rw [Correction.price_id]
    exact le_add_of_nonneg_of_le goal_pos.le (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (cost j) (column_nonneg _ _))
  obtain ⟨cs,⟨l⟩,⟨u⟩⟩ := data
  have fp := fee_nn (M:=M) (K:=K) (T:=T) kp
  have zle := mul_le_mul_of_nonneg_left rv fp
  have zu : fee M K T κ*goalRate n p ≤ L*V :=
    zle.trans (mul_le_mul_of_nonneg_right fl vp.le)
  have su : d + fee M K T κ*goalRate n p ≤ shifts M K T κ J 1*V := by
    rw [shifts,add_mul];exact add_le_add le_rfl zle
  obtain ⟨p₁,p₂,e₁,e₂⟩ := fit_width cst ac vp ok.2.2 cs rfl cmp.1
    (mul_nonneg fp goal_pos.le) zu su
  have wp := mul_pos cst.lp vp
  have low := trial_low cst ac.1 vp ok.2.2 cs
  have left := run_bracket mn cst.eta kp ku law loc lo rs ok.1 hv cmp
    (show η/4 ≤ a-c-L*V-d by unfold c d;linarith only [low,wp])
  have right := run_bracket mn cst.eta kp ku law loc lo rs ok.1 hv cmp
    (show η/4 ≤ a-c+L*V-d by unfold c d;linarith only [low,wp])
  have lq := (l.mass mn cst.eta kp ku law fac loc lo rs ok.1 hv p₁ ap rv sum).1 rfl
  have uq := (u.mass mn cst.eta kp ku law fac loc lo rs ok.1 hv p₂ ap rv sum).2 rfl
  have wide := mul_lt_mul_of_pos_right room vp
  unfold requiredWidth at wide
  apply quantile_interval
  · linarith only [wide,rv,left.2,lq,(abs_le.mp e₁).2]
  · linarith only [wide,rv,right.1,uq,(abs_le.mp e₂).1]

end SparseRank
end Counts
end HD44.Six
