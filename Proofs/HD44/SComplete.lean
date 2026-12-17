import HD44.SCharge
import HD44.SWords
import HD44.SImplicitBound
import HD44.SSheet
import HD44.SCorrection
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c C M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows p p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}

namespace Canon
open TrialPoly (Coord basisVec liftRow fixed pulse)
open Winner (dot freq)
variable {d : ℕ} {L : Fin d → Fin p → Params p}

theorem cost_contribution (eq : scatter P n x₀ = gram D)
    (h : Central n D q η T a) (ep : 0 < η) (loc : Location n p q T)
    (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (bn : 0 ≤ b) (lift : ∀ J : Finset (Fin p), J.card ≤ order n p → Nonempty (Controlled D J b))
    (l : Fin p) (sn : 0 ≤ s) (rn : 0 ≤ R)
    (paid : (∑ k ∈ Finset.range (order n p+1),
      ∑ J ∈ (univ : Finset (Fin p)).powersetCard k,
      obsCharge n D q a (Jet.Frame.tenPrice (wordPrice η T b)) (pulse l s) J) ≤ R)
    (hi : I.card ≤ order n p) (dp : 1 ≤ d) (hd : d ≤ 6) (sl : SingleLane L) (size : LaneSize L) :
    √(Dsize n p) * costSum P n q a I L x₀ l s sn ≤ q * ((√T)^5 * Implicit.implicitPrice η T R) *
      obsCharge n D q a (Jet.Frame.tenPrice (wordPrice η T b)) (pulse l s) I := by
  have bp := wordPrice_one η T b
  have words := mixed_words eq h loc nl bn lift size
  have r₀ := rank_cost eq h hd sl bp (words true) l sn paid
  have r₁ := (through_ten L l sn _ hd _).trans r₀
  have g₀ := gauss_cost_all hd sl bp (fun ne => words false I ne hi) l sn
  have g₁ := (through_ten L l sn _ hd _).trans g₀
  exact scale_cost loc dp hd (Implicit.implicitPrice_nn ep (zero_lt_one.trans_le loc.Ap) rn)
    (charge_nonneg bp l sn) (Implicit.costSum_bound eq h hi hd r₁) g₁

/-- Simultaneous bounds for both corrections at the origin and along the
empirical segment. The constants do not depend on the dimension or sample size. -/
theorem sheet_final (ep : 0 < η) (tp : 0 < T) (bn : 0 ≤ b) (R : ℝ) (rp : 1 ≤ R) :
    ∃ Q : ℝ, 0 ≤ Q ∧ SheetFinal η T b (wordPrice η T b) R Q := by
  have rn := zero_le_one.trans rp
  have pn := Implicit.implicitPrice_nn ep tp rn
  have un := zero_le_one.trans sheetPrice_one
  refine ⟨sheetPrice * (2 * ((√T)^5 * Implicit.implicitPrice η T R)),by positivity,?_⟩
  intro n p _ _ P D x₀ q a s k I eq h loc nl lift hc l sn paid hk hi
  have c₄ := cost_contribution eq h ep loc nl bn lift l sn rn paid hi
    (by decide : 1 ≤ 4) (by decide) (single_lane4 p) (size_lane4 p)
  have c₆ := cost_contribution eq h ep loc nl bn lift l sn rn paid hi
    (by decide : 1 ≤ 6) (by decide) (single_lane6 p) (size_lane6 p)
  refine (mul_le_mul_of_nonneg_left (sheet_bound eq h hi hc hk l sn) (sqrt_nonneg _)).trans ?_
  rw [mul_left_comm,mul_add (√(Dsize n p))]
  exact (mul_le_mul_of_nonneg_left (add_le_add c₄ c₆) un).trans_eq (by ring)

/-- The complete derivative estimate for the two observed polynomial corrections. -/
theorem correction_derivatives (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) :
    CorrectionDerivativeBounds η M κ K b ρ :=
  correction_of_sheets ep mn kp ku (wordPrice_one η (locationCost η K) (4/κ))
    (sheet_final ep (zero_lt_one.trans_le (one_location ep K)) (by positivity))

end Canon
end Observed
end Cubic
end Osc

namespace Counts.SparseRank
/-- The remaining two inputs are probability comparisons for the fitted
and observed experiments respectively. -/
theorem target_of_probability_bounds (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (fit : SpatialFittedBounds η M κ K b ρ)
    (obs : ObservedIntegralBounds η M κ K b ρ) :
    HD44.Target η M κ K b ρ :=
  target_of_spatial_bounds ep eu mn kp ku bp ru fit
    (Osc.Cubic.Observed.Canon.correction_derivatives ep mn kp ku) obs
end Counts.SparseRank
end HD44.Six
