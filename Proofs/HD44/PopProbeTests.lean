import HD44.FitProbeTests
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

variable {ω : Weights p C} {S : ℝ}

def popApprox (P : RowLaw p) (n : ℕ) (F : Mat p) (q a : ℝ) :=
  let f := popJet P n F q a
  addJet (diagonal n (rowsOf F) q (a-tally n f)) f

/-- Retain both random terms inside the observed event. -/
def observedSet (ω : Weights p C) (q a M K T κ J Z L sign : ℝ) (Y : Rows n p) :=
  let V := budget n 0 ω Y
  flags (trim Y) q (a-jetH q a Y+sign*(9*(L*V)+HD44.Six.scale J Z*V+
    fee M K T κ*goalRate n p))

def PopulationLocal (P : RowLaw p) (n : ℕ) (F : Mat p) (ω : Weights p C)
    (q a B T κ M K J Z L : ℝ) :=
  JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q a) ∧
  ∀ sign ∈ ({-1,1} : Set ℝ), Estimate (sample P n)
    (observedSet ω q a M K T κ J Z L sign) n F q B T κ (goalRate n p)
      (fun _ => 0) (popApprox P n F q a)

def reserveMass (B K T : ℝ) := allocateCost 1 B K T

theorem choose_reserve (ku : 0 < K) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (bp : 2 ≤ B) :
    ∃ ω : Weights p (reserveMass B K T), dominates ω ∧ ∀ j, expenses F q B j ≤ ω.w j := by
  have up : ∑ j, expenses F q B j ≤ incidencePrice B K T :=
    total_expenses ku law fac loc (by linarith)
  have u := reserve (uniformWeights p) bp up
  exact ⟨augment (uniformWeights p) bp up,u.1,u.2.2⟩

theorem population_both (kp : 0 < κ) (ku : 0 < K) (ep : 0 < η)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (pos : located p q η δ K) (r : Regime n p M κ)
    (ac : a ∈ Set.Icc η (1-η)) (bp : 2 ≤ B)
    (sm : price K T (exp 4)*goalRate n p ≤ η/4)
    (room : (2*reserveMass B K T+1)*√(goalRate n p) ≤ η/2)
    (lc : PopulationLocal P n F ω q a B T κ M K J Z L) :
    ∀ sign ∈ ({-1,1} : Set ℝ), Nonempty (BlockTest (sample P n)
      (observedSet ω q a M K T κ J Z L sign) n F q B T κ (goalRate n p)
      (fun _ => 0) a 0) := by
  let f := popJet P n F q a
  have one : 1 ≤ B := by linarith
  obtain ⟨ω',_,cost⟩ := choose_reserve ku law fac loc bp
  have h : |tally n f| ≤ η/2 := (local_size_population one cost (popJet_empty _ _ _ _ _)
    (lc.1.size one)).trans room
  have pa : padded η (a-tally n f) := central_shift ac
    (by rw [sub_right_comm,sub_self,zero_sub,abs_neg];exact h)
  obtain ⟨qs,eq⟩ := pop_diagonal_sum kp ku ep law fac loc pos r sm pa
  intro sign hs
  apply combine (f:=diagonal n (rowsOf F) q (a-tally n f)) one zero_le_one
    (by linarith) (diagonal_empty _) (popJet_empty _ _ _ _ _) (fun I _ => pop_major law fac qs I)
    lc.1 (lc.2 sign hs)
  change |tally n (diagonal n (rowsOf F) q (a-tally n f)) + tally n f - a| ≤ 0
  rw [eq,sub_add_cancel,sub_self,abs_zero]

theorem central_room (ep : 0 < η) (B K T : ℝ) :
    ∀ᶠ u : ℝ in 𝓝 (0:ℝ), price K T (exp 4)*u ≤ η/4 ∧
      (2*reserveMass B K T+1)*√u ≤ η/2 ∧ B*u ≤ 1 := by
  have c : ContinuousAt (fun u : ℝ => price K T (exp 4)*u) 0 := by fun_prop
  have d : ContinuousAt (fun u : ℝ => (2*reserveMass B K T+1)*√u) 0 := by fun_prop
  have e : ContinuousAt (fun u : ℝ => B*u) 0 := by fun_prop
  filter_upwards [c.eventually (gt_mem_nhds (b:=η/4) (by simp;linarith)),
    d.eventually (gt_mem_nhds (b:=η/2) (by simpa using half_pos ep)),
    e.eventually (gt_mem_nhds (b:=1) (by simp))] with u x y z
  exact ⟨le_of_lt x,le_of_lt y,le_of_lt z⟩

end SparseRank
end Counts
end HD44.Six
