import HD44.SlotFourth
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

/-- The only fitted differentiability input is on the segment for a
fixed design and a fixed multiplier vector. Its fourth derivative is
controlled by a sum of products of four centered scatter increments. -/
structure TrialPath (Y : Rows n p) (ξ : Vec n) (q t value : ℝ)
    (U : Majorant ω j S) where
  f : ℝ → ℝ
  endpoint : f 1 = boundAt (weighted (trim Y) ξ) q t j
  jet : cubic f = value
  smooth : ContDiffOn ℝ 4 f unitSeg
  fourth : ∀ v ∈ unitSeg, q * |iteratedDerivWithin 4 f unitSeg v| ≤ fitFourthBill Y ξ U

def trialCost (S M : ℝ) := 4 + 4*S*slotC M

theorem TrialPath.error (qp : 0 < q) {U : Majorant ω j S}
    (d : TrialPath Y ξ q t a U) :
    q * |boundAt (weighted (trim Y) ξ) q t j - a| ≤ fitFourthBill Y ξ U := by
  have c : ∀ v ∈ unitSeg, ‖iteratedDerivWithin (3+1) d.f unitSeg v‖ ≤
      fitFourthBill Y ξ U / q := by
    intro v hv
    rw [Real.norm_eq_abs,le_div_iff₀ qp,mul_comm]
    exact d.fourth v hv
  have z := taylor_mean_remainder_bound (f:=d.f) (n:=3)
    (show (0:ℝ) ≤ 1 by norm_num) d.smooth (show (1:ℝ) ∈ unitSeg from ⟨zero_le_one,le_rfl⟩) c
  have nn : 0 ≤ fitFourthBill Y ξ U := sum_nonneg fun i _ => mul_nonneg (U.nn i) (abs_nonneg _)
  rw [←d.jet,←d.endpoint,mul_comm,←le_div_iff₀ qp]
  change ‖d.f 1 - cubic d.f‖ ≤ _ at z
  norm_num [Real.norm_eq_abs,Nat.factorial] at z
  linarith only [z,div_nonneg nn qp.le]

def TrialSmooth (Y : Rows n p) (ω : Weights p C) (q t M S : ℝ)
    (G : Fin p → Vec n → ℝ) :=
  ∀ ξ : Vec n, (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ j : Fin p,
    ∃ U : Majorant ω j S, Nonempty (TrialPath Y ξ q t (G j ξ) U)

theorem trial_near {G : Fin p → Vec n → ℝ} (reg : Regular P M Y)
    (hw : ∀ i, |ξ i| ≤ 4) (hz : calm Y M 4 ξ) (qp : 0 < q)
    (tiny : 1024*S*widthGram n p M 4 ^ 2 ≤ 1) (paths : TrialSmooth Y ω q t M S G) :
    nearFaces Y q t (trialCost S M) (budget n 0 ω Y) G ξ := by
  intro j
  obtain ⟨U,⟨d⟩⟩ := paths ξ hw hz j
  unfold columnShift
  rw [le_div_iff₀ qp,mul_comm]
  refine (d.error qp).trans (le_min ((fit_bill_small reg hw hz U).trans tiny) ?_)
  exact (fit_bill_charge reg hw hz U).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by norm_num)) (add_nonneg (budget_pos le_rfl ω Y).le (cc_nn Y j)))

theorem trial_probability {G : Fin p → Vec n → ℝ} (reg : Regular P M Y)
    (hv : ν = W₁ ∨ ν = W₂) (qp : 0 < q) (sp : 0 ≤ S)
    (tiny : 1024*S*widthGram n p M 4 ^ 2 ≤ 1) (paths : TrialSmooth Y ω q t M S G) :
    (sample ν n).real {z | ¬ nearFaces Y q t (trialCost S M) (budget n 0 ω Y) G z} ≤
      trialCost S M*budget n 0 ω Y := by
  have wt : Wild45.Weight ν := by rcases hv with rfl|rfl;exact Wild45.weight1;exact Wild45.weight2
  have bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ 4 := by
    rcases hv with rfl|rfl;exact support1;exact support2
  have a : 4 ≤ trialCost S M := le_add_of_nonneg_right (by unfold slotC;positivity)
  refine (real_ae ?_).trans ((calm_exception wt (by norm_num : (0:ℝ) < 4) bn reg.reg).trans
    (mul_le_mul a (rate_le Y ω) goal_pos.le (by linarith)))
  filter_upwards [support_sample (n:=n) bn] with w hw
  intro bad calmw
  have cap (i) : |w i| ≤ 4 := by rw [←hw i];exact cap_core (by norm_num) _
  exact bad (trial_near reg cap calmw qp tiny paths)

end SparseRank
end Counts
end HD44.Six
