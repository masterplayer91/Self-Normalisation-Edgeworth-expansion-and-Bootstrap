import HD44.LocalCharge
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

open Correction
variable {V : ℝ} {e : Fin p → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {event : Set Ω} {target loss : ℝ}

open scoped symmDiff
/-- Estimates on individual exceedance sets. The signed truncated sum is
kept separate from the probability comparisons so it can be evaluated
by differentiation of the sparse Gaussian rank. -/
structure LocalExpansion (μ : Measure Ω) (n : ℕ) (F : Mat p)
    (q A T κ V : ℝ) (e : Fin p → ℝ) where
  X : Ω → Finset (Fin p)
  measurable : ∀ J, MeasurableSet (X ⁻¹' {J})
  f : Finset (Fin p) → ℝ
  unit : f ∅ = 1
  major : ∀ I : Finset (Fin p), I.card ≤ depth n → |f I| ≤ cover (table F q) A I
  one : ∀ j : Fin p, 1 < A * losses V e j →
    μ.real {x|j ∈ X x} ≤ A * gaussTail q
  local_estimate : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ depth n →
    (∀ j ∈ I, A^I.card * losses V e j ≤ 1) →
    |μ.real {x| I ⊆ X x} - f I| ≤ localError n F q A T κ V e I

def cut (n : ℕ) (f : Finset (Fin p) → ℝ) (I : Finset (Fin p)) :=
  if I.card ≤ depth n then f I else 0

theorem cut_value (n : ℕ) (f : Finset (Fin p) → ℝ) :
    partialSum (cut n f) univ (depth n) = partialSum f univ (depth n) := by
  apply sum_congr rfl
  intro k hk
  apply congrArg (fun x : ℝ => (-1:ℝ)^k*x)
  apply sum_congr rfl
  intro J hJ
  exact if_pos ((mem_powersetCard.mp hJ).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk)))

def LocalExpansion.layers (kp : 0 < κ) (kp' : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ap : 2 ≤ A)
    (rv : goalRate n p ≤ V) (en : ∀ j, 0 ≤ e j)
    (sum : ∑ j, expenses F q A j * e j ≤ V)
    (d : LocalExpansion μ n F q A T κ V e)
    (value : |partialSum d.f univ (depth n) - target| ≤ loss) :
    Layers μ p target (combined A K T * V + loss) where
  S := univ
  X := d.X
  meas := d.measurable
  w := table F q
  wn := table_nn _ _
  z := A
  zn := by linarith
  d := losses V e
  dn := fun j => add_nonneg (goal_pos.le.trans rv) (en j)
  u := factorCost A
  mono := fc_mono (by linarith)
  un := fc_nn (by linarith)
  f := cut n d.f
  m := depth n
  mp := Nat.succ_pos _
  major := by
    intro I _
    unfold cut
    split
    · exact d.major _ (by assumption)
    · rw [abs_zero];exact cover_nn (table_nn F q) (by linarith) I
  singleton := by
    intro I _ hI bad
    obtain ⟨j,rfl⟩ := card_eq_one.mp hI
    simp only [admissible,mem_singleton,forall_eq,factorCost,card_singleton,pow_one,not_le] at bad
    simpa only [cover,card_singleton,pow_one,singleton law.std fac,singleton_subset_iff] using d.one j bad
  cmp := by
    intro I _ hi hd
    rw [cut,if_pos hi]
    rcases eq_empty_or_nonempty I with rfl|hn
    · simp [d.unit,Measure.real,toll]
    · exact (d.local_estimate I hn hi hd).trans (local_charge kp law fac loc ap rv en hn)
  remainder := by
    rw [cut_value]
    exact add_le_add (total_charge kp' law fac loc ap rv sum) value

theorem LocalExpansion.sandwich (kp : 0 < κ) (kp' : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ap : 2 ≤ A)
    (rv : goalRate n p ≤ V) (en : ∀ j, 0 ≤ e j)
    (sum : ∑ j, expenses F q A j * e j ≤ V)
    (d : LocalExpansion μ n F q A T κ V e)
    (cost : μ.real (event ∆ {x|d.X x = ∅}) +
      |partialSum d.f univ (depth n)-target| ≤ loss)
    (room : combined A K T * V + loss ≤ R) :
    Sandwich μ p event target R := by
  let g := d.layers kp kp' law fac loc ap rv en sum (target:=target) le_rfl
  refine ⟨event ∆ {x|d.X x = ∅},_,g,g,by linarith only [cost,room],?_,?_⟩
  · intro x hx h
    have e : d.X x = ∅ := by
      change (univ ∩ d.X x).card = 0 at h;simpa using h
    exact of_not_not fun ne => hx (Or.inr ⟨e,ne⟩)
  · intro x hx h
    have e : d.X x = ∅ := of_not_not fun ne => hx (Or.inl ⟨h,ne⟩)
    change (univ ∩ d.X x).card = 0
    simp [e]

end Counts
end HD44.Six
