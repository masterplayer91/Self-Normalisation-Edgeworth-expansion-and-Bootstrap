import HD44.ObsPolyCurve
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
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}


theorem shift_width (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p < 1) (s : Slot p) :
    |delta P n s| ≤ widthGram n p M 4 := by
  have e := eps_pos (n:=n) (p:=p)
  have l := log_pos rs
  apply (delta_bound mn mom rs.le s).trans
  rw [widthGram,mul_comm (eps n p)]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) e.le) (by positivity)

theorem blend (a b : ℝ) (hv : v ∈ unitSeg) (ha : |a| ≤ H) (hb : |b| ≤ H) :
    |a+v*(b-a)| ≤ H := by
  rw [show a+v*(b-a)=(1-v)*a+v*b by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hv.2),abs_of_nonneg hv.1]
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv.2),mul_le_mul_of_nonneg_left hb hv.1]

theorem coord4_bound (reg : Correction.Regular P M Y) (mom : Sixth (P:Measure (Vec p)) M)
    (hv : v ∈ unitSeg) (t : Jet.Tuple p 4) :
    |coord4 P n (v • centered P Y) t| ≤ 4*widthGram n p M 4 := by
  let s := Slot.fourth (t 0) (t 1) (t 2) (t 3)
  have z := shift_width (n:=n) reg.mn mom reg.rs s
  have h : |Slot.increment P Y s| ≤ 4*widthGram n p M 4 :=
    (v4_bound reg (t 0) (t 1) (t 2) (t 3)).trans (by
      linarith only [radius_small reg (t 0),radius_small reg (t 1),
        radius_small reg (t 2),radius_small reg (t 3)])
  exact blend (delta P n s) (Slot.increment P Y s) hv
    (by linarith only [z,abs_nonneg (delta P n s)]) h

theorem coord3_bound (reg : Correction.Regular P M Y) (mom : Sixth (P:Measure (Vec p)) M)
    (hv : v ∈ unitSeg) (i j k : Fin p) :
    |addCenter P n (v • centered P Y) (.third i j k)| ≤ √(2*widthGram n p M 4) := by
  let s := Slot.third i j k
  have z := shift_width (n:=n) reg.mn mom reg.rs s
  have u : |delta P n s| ≤ √(2*widthGram n p M 4) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [abs_nonneg (delta P n s),reg.width]
  have h : |Slot.increment P Y s| ≤ √(2*widthGram n p M 4) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (v3_bound reg i j k).trans (by linarith only [radius_small reg j,radius_small reg k])
  exact blend (delta P n s) (Slot.increment P Y s) hv u h

theorem coord33_bound (reg : Correction.Regular P M Y) (mom : Sixth (P:Measure (Vec p)) M)
    (hv : v ∈ unitSeg) (t : Jet.Tuple p 6) :
    |coord33 P n (v • centered P Y) t| ≤ 2*widthGram n p M 4 := by
  have wn := (radius_nn reg (t 0)).trans (radius_small reg (t 0))
  rw [coord33,abs_mul]
  exact (mul_le_mul (coord3_bound reg mom hv _ _ _) (coord3_bound reg mom hv _ _ _)
    (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))

end Observed
end Cubic
end Osc
end HD44.Six
