import HD44.ActiveBlocks
import HD44.FlagTails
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
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {D : Ω → Rows n p}

def flagMass (μ : Measure Ω) (D : Ω → Rows n p) (q t : ℝ) :=
  μ.real {z | flags (D z) q t = ∅}

theorem flag_bracket (D : Ω → Rows n p) (low : η/4 ≤ t)
    (ex : μ.real {x | ¬Control (D x) q η T δ} ≤ b) :
    flagMass μ D q (t-δ) ≤ b + μ.real {x | rawRank (D x) ≤ t} ∧
    μ.real {x | rawRank (D x) ≤ t} ≤ b + flagMass μ D q (t+δ) := by
  constructor
  · refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add ex le_rfl))
    intro x hx
    exact or_iff_not_imp_left.mpr fun h => (of_not_not h : Control (D x) q η T δ).below low hx
  · refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add ex le_rfl))
    intro x hx
    exact or_iff_not_imp_left.mpr fun h => (of_not_not h : Control (D x) q η T δ).above low hx

def runFlags (Y : Rows n p) (q t : ℝ) (w : Vec n) := flags (weighted (trim Y) w) q t
def runMass (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (q t : ℝ) :=
  flagMass (sample ν n) (weighted (trim Y)) q t

theorem run_meas (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) :
    MeasurableSet (runFlags Y q t ⁻¹' {I}) :=
  flags_meas (D:=weighted (trim Y)) (v:=fun _ => t)
    (by unfold weighted;fun_prop) measurable_const I

theorem run_bracket (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (r : goalRate n p < window η M K T κ) (g : Mill.design P M Y)
    (hv : ν = W₁ ∨ ν = W₂) (cmp : compares Y η d) (low : η/4 ≤ t-d) :
    let R := goalRate n p
    let z := fee M K T κ * R
    runMass ν Y q (t-d-z) ≤ 4*R + (d + fit ν Y t) ∧
    fit ν Y t ≤ d + (4*R + runMass ν Y q (t+d+z)) := by
  have ex := weighted_failure mn ep kp ku law loc lo r g hv
  have cmp' : Mill.bracket ν Y t d := by
    rcases hv with rfl|rfl
    · exact (cmp.2 t low).2.2.1
    · exact (cmp.2 t low).2.2.2
  have a := flag_bracket (weighted (trim Y)) low ex
  have b := flag_bracket (weighted (trim Y))
    (show η/4 ≤ t+d by linarith [cmp.1]) ex
  exact ⟨a.1.trans (add_le_add le_rfl cmp'.1),cmp'.2.trans (add_le_add le_rfl b.2)⟩

def TestAt (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (F : Mat p)
    (q A T κ V t target S : ℝ) :=
  Nonempty (BlockTest (sample ν n) (runFlags Y q t) n F q A T κ V (columnCost Y) target (S*V))

theorem run_estimate (kp : 0 < κ) (ku : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (big : exp 4 ≤ A)
    (rv : goalRate n p ≤ V) (sum : ∑ j, expenses F q A j * columnCost Y j ≤ V)
    (tail : ∀ j, (sample ν n).real {w | j ∈ runFlags Y q t w} ≤ A * gaussTail q)
    (test : TestAt ν Y F q A T κ V t a S) :
    |runMass ν Y q t - a| ≤ (combined A K T + S)*V := by
  obtain ⟨w⟩ := test
  rw [add_mul]
  exact w.bound kp ku law fac loc big rv (column_nonneg _) sum (fun j _ => tail j) (run_meas Y q t)

/-- Only a lower probability test at the upper trial point and an upper
probability test at the lower trial point enter each left quantile. -/
def TwoTests (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (F : Mat p)
    (q A T κ M K V a c d w S : ℝ) :=
  let z := fee M K T κ * goalRate n p
  TestAt ν Y F q A T κ V (a-c-w+d+z) (a-w) S ∧
  TestAt ν Y F q A T κ V (a-c+w-d-z) (a+w) S

theorem quantile (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (r : goalRate n p < window η M K T κ)
    (g : Mill.design P M Y) (hv : ν = W₁ ∨ ν = W₂) (cmp : compares Y η d)
    (eu : η < 1/2) (price : 2 * millsPrice (wc M T 4) T ≤ A)
    (big : exp 4 ≤ A) (rv : goalRate n p ≤ V)
    (sum : ∑ j, expenses F q A j * columnCost Y j ≤ V)
    (low : η/4 ≤ a-c-w-d) (room : d+4*V+(combined A K T + S)*V < w) (wp : 0 ≤ w)
    (tests : TwoTests ν Y F q A T κ M K V a c d w S) :
    |runQuantile ν Y a - (a-c)| ≤ w := by
  have l := run_bracket mn ep kp ku law loc lo r g hv cmp low
  have u := run_bracket mn ep kp ku law loc lo r g hv cmp
    (show η/4 ≤ a-c+w-d by linarith only [low,wp])
  have pay := single_flag mn eu loc law.std (regime mn kp (lt_min_iff.mp r).1) lo g hv price
    ((exp_nonneg _).trans big)
  have h₁ := (abs_le.mp (run_estimate kp ku law fac loc big rv sum (pay _) tests.1)).2
  have h₂ := (abs_le.mp (run_estimate kp ku law fac loc big rv sum (pay _) tests.2)).1
  apply quantile_interval
  · linarith only [l.2,h₁,room,rv]
  · linarith only [u.1,h₂,room,rv]

end SparseRank
end Counts
end HD44.Six
