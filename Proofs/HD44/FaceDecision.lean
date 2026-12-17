import HD44.PolyInterval
import HD44.FaceRisk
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

variable {U : Correction.Faces n p}

theorem recover_event (cst : Constants η J 1 L δ) (ac : a ∈ Set.Icc η (1-η))
    (std : standardRows P) (reg : Correction.Regular P M Y)
    (loc : Location n p q T) (ch : Correction.Chart Y q η T)
    (motion : Correction.motion η T J 1 L ≤ L^2/2) (strip : L^2/2*δ ≤ 1/2)
    (sm : budget n 0 ω Y < δ) (size : |v| ≤ J*√(budget n 0 ω Y))
    (fit : |calibrated Y a - (a-v)| ≤ 9*(L*budget n 0 ω Y))
    (cmp : compares Y η (HD44.Six.scale J 1 * budget n 0 ω Y))
    (app : Correction.AtCenter q 1 L (a-v) U Y (budget n 0 ω Y))
    (off : Y ∉ touched ω q T L U) :
    method Y a ↔ Y ∈ Correction.region U := by
  have vp : 0 < budget n 0 ω Y := budget_pos le_rfl _ _
  let d := HD44.Six.scale J 1 * budget n 0 ω Y
  have low := trial_low cst ac.1 vp sm size
  have dn : 0 ≤ d := cmp.1
  have left : |calibrated Y a - d - (a-v)| ≤ (9*L+HD44.Six.scale J 1)*budget n 0 ω Y := by
    unfold d;rw [add_mul];apply abs_le.mpr;constructor <;>
      linarith only [(abs_le.mp fit).1,(abs_le.mp fit).2,cmp.1]
  have right : |calibrated Y a + d - (a-v)| ≤ (9*L+HD44.Six.scale J 1)*budget n 0 ω Y := by
    unfold d;rw [add_mul];apply abs_le.mpr;constructor <;>
      linarith only [(abs_le.mp fit).1,(abs_le.mp fit).2,cmp.1]
  have ct := (Correction.levels cst ac vp sm size left).1
  have far (j) : min 1 (L^2*(budget n 0 ω Y+columnCost Y j)) < Correction.gap q U j Y := by
    rw [←Correction.guard_eq std reg loc ch.gate ct le_rfl app j]
    exact lt_of_not_ge fun h => off ⟨j,h⟩
  have m := cmp.2 (calibrated Y a) (by linarith only [low,(abs_le.mp fit).1])
  exact ⟨fun h => (Correction.bracket cst ac ch vp sm size motion strip app far right).mp (m.2.1 h),
    fun h => m.1 ((Correction.bracket cst ac ch vp sm size motion strip app far left).mpr h)⟩

/-- Only the two marginal multiplier laws appear here. No population
intersection contains the actual fitted quantiles or their extrapolation. -/
def Fits (P : RowLaw p) (n : ℕ) (F : Mat p) (ω : Weights p C)
    (q a M K T κ A H J L δ : ℝ) :=
  ∀ Y : Rows n p, good P M 1 δ ω Y →
    |jetH q a Y| ≤ J*√(budget n 0 ω Y) ∧
    ∀ ν, ν = W₁ ∨ ν = W₂ → TrialFaces ν Y F q a M K T κ A H J L (budget n 0 ω Y)

theorem poly_decision (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q (locationCost η K))
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K (locationCost η K) κ)
    (rl : goalRate n p < Mill.limit η M K)
    (tune : Correction.Tuning η M K 1 1 1 J L δ) (ac : a ∈ Set.Icc η (1-η))
    (ap : 2 ≤ A) (fl : fee M K (locationCost η K) κ ≤ L)
    (room : requiredWidth M K (locationCost η K) κ A H J < L)
    (ok : good P M 1 δ ω Y) (cost : ∀ j, expenses F q A j ≤ ω.w j)
    (cmp : compares Y η (HD44.Six.scale J 1 * budget n 0 ω Y))
    (fit : Fits P n F ω q a M K (locationCost η K) κ A H J L δ)
    (app : Correction.AtCenter q 1 L (a-jetH q a Y) U Y (budget n 0 ω Y))
    (off : Y ∉ touched ω q (locationCost η K) L U) :
    method Y a ↔ Y ∈ Correction.region U := by
  have cst := tune.constants
  have reg := Correction.reg_of_limit mn cst.eta law.std rl ok.1
  have ch := Correction.chart_of_sample mn cst.eta law.std rl loc lo ok.1
  obtain ⟨size,runs⟩ := fit Y ok
  have cal := extrapolate (a:=a) (h:=jetH q a) (g:=jetG q a) Y
    (mul_nonneg cst.lp.le (budget_pos le_rfl ω Y).le)
    (fun ν hv => poly_interval mn kp ku law fac loc lo rs cst ac ap fl room ok cost cmp hv (runs ν hv))
  exact recover_event cst ac law.std reg loc ch tune.move tune.strip ok.2.2 size cal cmp app off

end SparseRank
end Counts
end HD44.Six
