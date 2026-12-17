import HD44.LabelWeights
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
variable {env : Envelope p B} {ν : ProbabilityMeasure ℝ} {S : ℝ} {x₀ : Rows n p}

structure Run (ν : ProbabilityMeasure ℝ) (G : Kernel env n)
    (F : Mat p) (x : Rows n p) (q A T κ t V S : ℝ) where
  localData : LocalExpansion (sample ν n) n F q A T κ V (columnCost x)
  base : Sheet p
  diag : collect n base = t
  jets : localData.f = fittedSheet G base x (Wild45.raw ν 4) t
  width : Boundary (sample ν n) p {w|rawRank (weighted (trim x) w) ≤ t}
    {w|localData.X w = ∅} S V (columnCost x)

theorem fitted_law (kp : 0 < κ) (kp' : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ap : 2 ≤ A) (sn : 0 ≤ S)
    (ω : Weights p C) (G : Kernel env n) (un : dominates ω)
    (dom : ∀ j, expenses F q A j ≤ ω.w j)
    (room : combined A K T + 3*S ≤ HD44.Six.scale J H)
    (run : ∀ t, |t-a| ≤ η/2 →
      Nonempty (Run ν G F x₀ q A T κ t (budget n 0 (env.weights ω) x₀) S)) :
    ArrayFit ν env (assemble G) x₀ ω η a J H := by
  intro t ht
  obtain ⟨d⟩ := run t ht
  obtain ⟨rv,sum⟩ := fitted_charge env ω x₀ dom ap
  let v := budget n 0 (env.weights ω) x₀
  refine d.localData.sandwich (loss:=3*S*v) kp kp' law fac loc ap rv
    (column_nonneg _) sum ?_ ?_
  · have e : partialSum d.localData.f univ (depth n) =
        t + contraction env (assemble G) (Wild45.raw ν 4) x₀ t := by
      rw [d.jets];exact fitted_identity G _ x₀ _ t d.diag
    rw [e,sub_self,abs_zero,add_zero]
    exact boundary_cost sn d.width (charge_fits env ω x₀ un)
  · rw [←add_mul]
    exact mul_le_mul_of_nonneg_right room (goal_pos.le.trans rv)

def outside (poly : Faces n p) (x : Rows n p) :=
  univ.filter fun j => poly j x < score x j

theorem outside_iff (poly : Faces n p) (x : Rows n p) :
    outside poly x = ∅ ↔ x ∈ region poly := by
  simp [outside,region,Finset.filter_eq_empty_iff]

structure Observed (P : RowLaw p) (poly : Faces n p)
    (F : Mat p) (q A T κ a : ℝ) where
  localData : LocalExpansion (sample P n) n F q A T κ (goalRate n p) (fun _ => 0)
  flags : localData.X = outside poly
  base : Sheet p
  count : ℕ
  weight : Fin count → ℝ
  jet : Fin count → Sheet p
  diag : collect n base = a - ∑ i,weight i * collect n (jet i)
  jets : localData.f = fun I => base I + ∑ i,weight i * jet i I

theorem observed_law (kp : 0 < κ) (kp' : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ap : 2 ≤ A)
    (room : combined A K T ≤ L) {poly : Faces n p}
    (d : Observed P poly F q A T κ a) :
    Sandwich (sample P n) p (region poly) a (L * goalRate n p) := by
  refine d.localData.sandwich (loss:=0) kp kp' law fac loc ap le_rfl (fun _ => le_rfl)
    (by simpa using (goal_pos (n:=n) (p:=p)).le) ?_ ?_
  · have z : {x|d.localData.X x = ∅} = region poly := by
      rw [d.flags];ext x;exact outside_iff poly x
    have e : partialSum d.localData.f univ (depth n) = a := by
      rw [d.jets];exact population_identity _ _ _ d.diag
    rw [e,z];simp
  · rw [add_zero];exact mul_le_mul_of_nonneg_right room goal_pos.le

end Counts
end HD44.Six
