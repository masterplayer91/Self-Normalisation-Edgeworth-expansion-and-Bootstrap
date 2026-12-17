import HD44.JetSum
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

def allocateCost (C A K T : ℝ) := C + 2 + incidencePrice A K T

def augment (ω : Weights p C) (ap : 2 ≤ A)
    (upper : ∑ j, expenses F q A j ≤ incidencePrice A K T) :
    Weights p (allocateCost C A K T) where
  w j := (uniformWeights p).w j + expenses F q A j + ω.w j
  nn j := add_nonneg (add_nonneg ((uniformWeights p).nn j)
    (expenses_nn (by linarith) F q j)) (ω.nn j)
  mass := by
    simp only [sum_add_distrib,allocateCost]
    linarith only [(uniformWeights p).mass,ω.mass,upper]

theorem reserve (ω : Weights p C) (ap : 2 ≤ A)
    (upper : ∑ j, expenses F q A j ≤ incidencePrice A K T) :
    dominates (augment ω ap upper) ∧ (∑ j,(augment ω ap upper).w j) + 1 ≤ allocateCost C A K T ∧
    ∀ j,expenses F q A j ≤ (augment ω ap upper).w j := by
  refine ⟨fun j => (le_add_of_nonneg_right (expenses_nn (by linarith : 1 ≤ A) F q j)).trans
    (le_add_of_nonneg_right (ω.nn j)),?_,fun j =>
      (le_add_of_nonneg_left ((uniformWeights p).nn j)).trans (le_add_of_nonneg_right (ω.nn j))⟩
  simp only [augment,sum_add_distrib,allocateCost]
  linarith only [(uniformWeights p).mass,ω.mass,upper]

open scoped symmDiff
/-- A global failure and individual boundary strips. The sum is over
coordinates, with the actual column cost paid only once. -/
def Boundary (μ : Measure Ω) (p : ℕ) (U W : Set Ω) (S V : ℝ) (e : Fin p → ℝ) : Prop :=
  ∃ (bad : Set Ω) (strip : Fin p → Set Ω), U ∆ W ⊆ bad ∪ ⋃ j,strip j ∧
  μ.real bad ≤ S * V ∧ ∀ j, μ.real (strip j) ≤ S * (p:ℝ)⁻¹ * (V + e j)

theorem boundary_cost {U W : Set Ω} {S : ℝ} (sn : 0 ≤ S)
    (h : Boundary μ p U W S V e) (bill : ∑ j, (p:ℝ)⁻¹ * e j ≤ V) :
    μ.real (U ∆ W) ≤ 3*S*V := by
  obtain ⟨bad,strip,inc,c,h⟩ := h
  have g := sum_le_sum (s:=univ) fun j _ => h j
  refine (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    ((add_le_add c ((measureReal_iUnion_fintype_le _).trans g)).trans ?_))
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  simp only [mul_add,sum_add_distrib,mul_assoc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_sum]
  have u : (p:ℝ)*(S*((p:ℝ)⁻¹*V)) = S*V := by field_simp
  rw [←mul_sum] at bill
  linarith only [u,mul_le_mul_of_nonneg_left bill sn]

theorem charge_fits (env : Envelope p B) (ω : Weights p C) (x : Rows n p)
    (d : dominates ω) :
    ∑ j, (p:ℝ)⁻¹ * columnCost x j ≤ budget n 0 (env.weights ω) x := by
  rw [price_id]
  exact le_add_of_nonneg_of_le goal_pos.le (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right ((d j).trans (env.enlarge ω j)) (column_nonneg _ _))

end Counts
end HD44.Six
