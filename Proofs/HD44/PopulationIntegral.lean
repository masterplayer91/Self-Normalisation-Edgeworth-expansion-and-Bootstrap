import HD44.FaceIntegrals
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

open Correction
variable {ξ : Vec n} {j : Fin p} {U : Correction.Faces n p}

structure PopulationIntegral (P : RowLaw p) (n : ℕ) (F : Mat p) (ω : Weights p C)
    (q a M T κ δ B Z H : ℝ) where
  U : Correction.Faces n p
  empirical : Osc.Cubic.Empirical P Z U
  coefficient : JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q a)
  paths : ∀ Y : Rows n p, good P M 1 δ ω Y → ∀ j : Fin p,
    ∃ W : Majorant ω j H, Nonempty (ObservedPath P Y q a (U j Y) W)
  integral : IntegralEstimate (sample P n) (obsNumer n p) U n F q B T κ
    (goalRate n p) (fun _ => 0) (popApprox P n F q a)

theorem observed_of_integral (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q (locationCost η K))
    (lo : lowerChart P n M 4 q η) (pos : located p q η (stepSize η) K)
    (rs : goalRate n p < window η M K (locationCost η K) κ)
    (rl : goalRate n p < Mill.limit η M K) (cst : Constants η J 1 L δ)
    (ac : a ∈ Set.Icc η (1-η)) (bt : 2 ≤ B)
    (sm : price K (locationCost η K) (exp 4)*goalRate n p ≤ η/4)
    (room : (2*reserveMass B K (locationCost η K)+1)*√(goalRate n p) ≤ η/2)
    (rs' : goalRate n p < remainderLimit M H)
    (small : (2*Winner.inverseCost η (locationCost η K)*fee M K (locationCost η K) κ + H)
      *goalRate n p ≤ 1/4)
    (large : observedCostAt η K M κ H ≤ L^2/2)
    (fit : Fits P n F ω q a M K (locationCost η K) κ A S J L δ)
    (data : PopulationIntegral P n F ω q a M (locationCost η K) κ δ B Z H) :
    Nonempty (PopulationFaces P n F ω q a M (locationCost η K) κ η δ B Z L) := by
  let f := popJet P n F q a
  have one : 1 ≤ B := by linarith
  obtain ⟨ω',_,cost⟩ := choose_reserve ku law fac loc bt
  have h : |tally n f| ≤ η/2 := (local_size_population one cost (popJet_empty _ _ _ _ _)
    (data.coefficient.size one)).trans room
  have pa : padded η (a-tally n f) := central_shift ac
    (by rw [sub_right_comm,sub_self,zero_sub,abs_neg];exact h)
  obtain ⟨qs,_⟩ := pop_diagonal_sum kp ku cst.eta law fac loc pos
    (regime mn kp (lt_min_iff.mp rs).1) sm pa
  refine ⟨⟨data.U,data.empirical,h,?_,?_⟩⟩
  · intro Y ok
    exact observed_center mn kp ku law loc lo rs rl cst ac ok (fit Y ok).1
      rs' small large (data.paths Y ok)
  exact blocks_of_integrals (φ:=diagonal n (rowsOf F) q (a-tally n f)) one zero_le_one
    (by linarith) (fun I _ => pop_major law fac qs I) data.coefficient data.integral

end SparseRank
end Counts
end HD44.Six
