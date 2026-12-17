import HD44.SandwichFaces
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
def obsNumer (n p : ℕ) (j : Fin p) (x : Rows n p) := Correction.score x j

def extra (ω : Weights p C) (j : Fin p) : Weights p (C+1) where
  w k := ω.w k + if k = j then 1 else 0
  nn k := add_nonneg (ω.nn k) (by split <;> norm_num)
  mass := by simpa [sum_add_distrib] using add_le_add_left ω.mass (1:ℝ)

theorem extra_budget (ω : Weights p C) (j : Fin p) (x : Rows n p) :
    budget n 0 (extra ω j) x = budget n 0 ω x + columnCost x j := by
  rw [Correction.price_id,Correction.price_id]
  simp [extra,add_mul,sum_add_distrib,ite_mul]
  ring

theorem thin_larger {f : Rows n p → ℝ} (h : Thin P f 1 H) (hl : H ≤ L) :
    Thin P f 1 L := by
  have up (t) (rt : goalRate n p ≤ t) : H*t/p ≤ L*t/p :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl (goal_pos.le.trans rt)) (Nat.cast_nonneg _)
  exact ⟨h.meas,fun t rt => (h.zero t rt).trans (up t rt),
    fun i y t rt => (h.one i y t rt).trans (up t rt),
    fun i j ne y t rt => (h.two i j ne y t rt).trans (up t rt)⟩

def touched (ω : Weights p C) (q T L : ℝ) (U : Correction.Faces n p) :=
  {x | ∃ j, Correction.guard q T U j x ≤ min 1 (L^2*(budget n 0 ω x + columnCost x j))}

def guardFee (C L M : ℝ) := 11*L*faceSize (C+1) L M

theorem risk_paid (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (zp : 1+4*M ≤ Z)
    (emp : Osc.Cubic.Empirical P Z U) (rs : goalRate n p < Osc.Cubic.radius M Z T b ρ)
    (ol : 1 ≤ L) (cl : Osc.Cubic.cost M Z T b ρ ≤ L) (ω : Weights p C) :
    (sample P n).real (touched ω q T L U) ≤ guardFee C L M*goalRate n p := by
  have cn : 0 ≤ C := le_trans (sum_nonneg fun j _ => ω.nn j) ω.mass
  have u := thin_transfer law.mom mn (show 0 ≤ C+1 by linarith) ol (le_refl (1:ℝ))
    (extra ω) (Correction.guard q T U)
      (fun j => thin_larger (Osc.Cubic.empirical_thin mn bp ru law loc zp emp rs j) cl)
  simpa only [touched,guardFee,extra_budget,mul_assoc] using u

theorem obs_meas (mn : 0 ≤ M) (law : Laws P M κ K b ρ)
    (loc : Location n p q T) (zp : 1+4*M ≤ Z) (emp : Osc.Cubic.Empirical P Z U) :
    ∀ I, MeasurableSet (failures (obsNumer n p) U ⁻¹' {I}) := by
  apply failures_meas
  · intro j
    have tr := Winner.trim_meas (n:=n) (p:=p)
    unfold obsNumer Correction.score
    fun_prop
  exact Osc.Cubic.faces_meas (Osc.Cubic.scale_faces mn law.mom
    (Osc.Cubic.polynomial_of_empirical mn law.mom loc.small zp emp))

end SparseRank
end Counts
end HD44.Six
