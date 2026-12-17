import HD44.RunBrackets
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
open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S U : ℝ}
variable {h g : Rows n p → ℝ}

def coeffAt (ν : ProbabilityMeasure ℝ) (h g : Rows n p → ℝ) (x : Rows n p) :=
  h x + (Wild45.raw ν 4 - 1)*g x

omit [NeZero n] in
theorem extrapolate (x : Rows n p) (wp : 0 ≤ w)
    (run : ∀ ν, ν = W₁ ∨ ν = W₂ →
      |runQuantile ν x a - (a-coeffAt ν h g x)| ≤ w) :
    |calibrated x a - (a-h x)| ≤ 9*w := by
  have p := abs_le.mp (run W₁ (.inl rfl))
  have q := abs_le.mp (run W₂ (.inr rfl))
  obtain ⟨m₁,m₂,_,_⟩ := Wild45.actual_moments
  rw [coeffAt,m₁] at p
  rw [coeffAt,m₂] at q
  unfold calibrated
  apply abs_le.mpr
  constructor <;> linarith

theorem pop_implications (ctrl : Control (trim Y) q η T δ) (cmp : compares Y η d)
    (low : η/4 ≤ a-h Y-9*w-d)
    (cal : |calibrated Y a - (a-h Y)| ≤ 9*w) :
    (flags (trim Y) q (a-h Y-9*w-d-δ) = ∅ → method Y a) ∧
    (method Y a → flags (trim Y) q (a-h Y+9*w+d+δ) = ∅) := by
  have cv := abs_le.mp cal
  have l : η/4 ≤ calibrated Y a-d := by linarith only [low,cv.1]
  have v := cmp.2 (calibrated Y a) l
  constructor
  · intro f
    exact v.1 ((ctrl.below low f).trans (by linarith only [cv.1]))
  · intro m
    exact ctrl.above (by linarith only [l,cv.2,cmp.1]) ((v.2.1 m).trans (by linarith only [cv.2]))

theorem trial_low (cst : Constants η J Z L δ) (ha : η ≤ a)
    (vp : 0 < V) (small : V < δ) (size : |c| ≤ J*√V) :
    η/4 ≤ a-c-9*(L*V)-HD44.Six.scale J Z*V := by
  have r := (width cst vp small size).1
  linarith only [ha,r,cst.eta,le_abs_self c]

/-- Data for the two conditional laws, using just one common fourth-moment
coefficient. No input here is a bound on a bootstrap quantile. -/
structure RunData (P : RowLaw p) (n : ℕ) (F : Mat p)
    (q η a M κ K T C A J Z L δ S : ℝ) where
  ω : Weights p C
  dom : dominates ω
  cost : ∀ j, expenses F q A j ≤ ω.w j
  h : Rows n p → ℝ
  g : Rows n p → ℝ
  meas : Measurable h
  size : ∀ x, good P M Z δ ω x → |h x| ≤ J * √(budget n 0 ω x)
  fitted : ∀ x, good P M Z δ ω x → ∀ ν, ν = W₁ ∨ ν = W₂ →
    let V := budget n 0 ω x
    let c := coeffAt ν h g x
    |c| ≤ J * √V ∧ TwoTests ν x F q A T κ M K V a c (HD44.Six.scale J Z*V) (L*V) S

def RunData.level (r : RunData P n F q η a M κ K T C A J Z L δ S) (sign : ℝ) (x : Rows n p) :=
  let V := budget n 0 r.ω x
  a - r.h x + sign * (9*(L*V) + HD44.Six.scale J Z*V + fee M K T κ * goalRate n p)

def RunData.obs (r : RunData P n F q η a M κ K T C A J Z L δ S) (sign : ℝ) (x : Rows n p) :=
  flags (trim x) q (r.level sign x)

theorem RunData.meas_obs (r : RunData P n F q η a M κ K T C A J Z L δ S) (sign : ℝ)
    (I : Finset (Fin p)) : MeasurableSet (r.obs sign ⁻¹' {I}) := by
  apply flags_meas Winner.trim_meas
  have hm := r.meas
  have b := budget_meas (n:=n) (m:=n) (K:=0) r.ω
  unfold level
  fun_prop

theorem RunData.pay (r : RunData P n F q η a M κ K T C A J Z L δ S) (x : Rows n p) :
    ∑ j, expenses F q A j * columnCost x j ≤ budget n 0 r.ω x := by
  rw [Correction.price_id]
  exact le_add_of_nonneg_of_le goal_pos.le (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (r.cost j) (column_nonneg _ _))

theorem RunData.decision (r : RunData P n F q η a M κ K T C A J Z L δ S)
    (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (small : goalRate n p < window η M K T κ)
    (eu : η < 1/2) (price : 2 * millsPrice (wc M T 4) T ≤ A)
    (big : exp 4 ≤ A) (ha : η ≤ a) (cst : Constants η J Z L δ)
    (room : HD44.Six.scale J Z + 4 + (combined A K T + S) < L)
    (ok : good P M Z δ r.ω Y) (cmp : compares Y η (HD44.Six.scale J Z * budget n 0 r.ω Y)) :
    (r.obs (-1) Y = ∅ → method Y a) ∧ (method Y a → r.obs 1 Y = ∅) := by
  let V := budget n 0 r.ω Y
  have vp : 0 < V := budget_pos le_rfl _ _
  have wp := mul_pos cst.lp vp
  have run (ν) (hv : ν = W₁ ∨ ν = W₂) :
      |runQuantile ν Y a - (a-coeffAt ν r.h r.g Y)| ≤ L*V := by
    obtain ⟨size,tests⟩ := r.fitted Y ok ν hv
    have l := trial_low cst ha vp ok.2.2 size
    exact quantile mn cst.eta kp ku law fac loc lo small ok.1 hv cmp eu price big
      (rate_le Y r.ω) (r.pay Y) (by linarith only [l,wp])
      (by simpa only [add_mul] using mul_lt_mul_of_pos_right room vp) wp.le tests
  have valid := uniform_control mn cst.eta kp ku law loc lo small
    (close_trimmed (regime mn kp (lt_min_iff.mp small).1).small ok.1 mn (by norm_num : (1:ℝ) ≤ 4))
  have d := pop_implications valid cmp (trial_low cst ha vp ok.2.2 (r.size Y ok))
    (extrapolate Y wp.le run)
  unfold obs level
  dsimp
  convert d using 2 <;> ring_nf

end SparseRank
end Counts
end HD44.Six
