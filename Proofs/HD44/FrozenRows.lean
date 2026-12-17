import HD44.BandGap
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}

def plug (i k : Fin n) (y : Vec p × Vec p) (l : Fin n) (x : Vec p) :=
  if l=k then y.2 else if l=i then y.1 else x

def drift (q s : ℝ) (j : Fin p) (i k : Fin n) (y : Vec p × Vec p)
    (l : Fin n) (x : Vec p) := s*kept n q j (plug i k y l x)

theorem plug_meas (i k l : Fin n) (y : Vec p × Vec p) : Measurable (plug i k y l) := by
  unfold plug
  by_cases u : l=k <;> by_cases v : l=i <;> simp [u,v,measurable_const,measurable_id']

variable (loc : Location n p q T) (ss : |s| = 1)
include loc ss
theorem drift_bd (j : Fin p) (i k : Fin n) (y : Vec p × Vec p) (l : Fin n) :
    Measurable (drift q s j i k y l) ∧ ∀ x, |drift q s j i k y l x| ≤ T := by
  refine ⟨measurable_const.mul ((kept_bd loc j).m.comp (plug_meas i k l y)),?_⟩
  intro x
  rw [drift,abs_mul,ss,one_mul];apply kept_cap loc

def tiltedRows (P : RowLaw p) (loc : Location n p q T) (ss : |s| = 1) (j : Fin p)
    (i k : Fin n) (y : Vec p × Vec p) (l : Fin n) : RowLaw p :=
  rowTilt P (drift q s j i k y l) (drift_bd loc ss j i k y l).1 (drift_bd loc ss j i k y l).2

theorem actual_product (P : RowLaw p) (j : Fin p) (i k : Fin n) (y : Vec p × Vec p) :
    (sample P n).tilted (exponent q T s j (frozen i k y)) =
      indRows (tiltedRows P loc ss j i k y) := by
  have e : exponent q T s j (frozen i k y) =
      (fun x => Mill.total (drift q s j i k y) x + (T+3-q^2)) := by
    ext x
    rw [exponent,mul_sub,kept_sum]
    change (∑ l,drift q s j i k y l (x l)) - _ + _ = _
    unfold Mill.total;ring
  have h (l : Fin n) : BD (drift q s j i k y l) :=
    ⟨(drift_bd loc ss j i k y l).1,T,zero_le_one.trans loc.Ap,(drift_bd loc ss j i k y l).2⟩
  rw [e,tilt_shift]
  exact tilt_pi (rep n P) _ h

theorem free_gap (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ)
    (small : goalRate n p < room M H T b ρ)
    (ac : mass n α ≤ H) (en : signal n α)
    (lo : 1 ≤ |t|) (hi : |t| ≤ lastFrequency (goalRate n p/q))
    (j : Fin p) (i k : Fin n) (y : Vec p × Vec p) (l : Fin n) :
    ‖phi (tiltedRows P loc ss j i k y l:Measure (Vec p)) (testPhase n α t)‖ ≤
      exp (-(lossRate b ρ T * min 1 (t^2/n))) :=
  tilted_gap mn hn bp ru law loc small ac en lo hi
    (drift_bd loc ss j i k y l).1 (drift_bd loc ss j i k y l).2
end Osc
end HD44.Six
