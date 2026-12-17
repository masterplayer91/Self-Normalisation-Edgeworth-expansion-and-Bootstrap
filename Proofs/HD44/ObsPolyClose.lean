import HD44.ObsPolyCenter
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


theorem close_zero (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p < 1) (i j : Fin p) :
    Dsize n p * |scatter P n 0 i j / n - correl P i j| ≤ widthGram n p M 4 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have mp := mu_pos (n:=n) (p:=p)
  have eq : scatter P n 0 i j / n - correl P i j =
      delta P n (.cov i j)/(n*mu n p^2) := by
    simp only [scatter,addCenter,Pi.zero_apply,add_zero,covariance_flip P j i]
    field_simp
    ring
  rw [eq,←mu_sq,abs_div,abs_of_pos (show 0 < n*mu n p^2 by positivity),
    mul_div_cancel₀ _ (show n*mu n p^2 ≠ 0 by positivity)]
  apply (cov_delta mn mom i j).trans
  have e := eps_pos (n:=n) (p:=p)
  have a : goalRate n p ≤ eps n p := by
    rw [←rate_eq]
    exact pow_le_of_le_one e.le (eps_le rs.le) (by decide)
  apply (mul_le_mul_of_nonneg_right a (show 0 ≤ 4*M by positivity)).trans
  rw [widthGram,mul_comm (eps n p)]
  have l := log_pos rs
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) e.le) (by positivity)

def withinChart (P : RowLaw p) (n : ℕ) (M : ℝ) (Q : CovArray p) :=
  ∀ i j, Dsize n p * |Q i j / n - correl P i j| ≤ widthGram n p M 4

theorem close_line (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p < 1) (g : Mill.design P M Y) (hv : v ∈ unitSeg) :
    withinChart P n M (scatter P n (v • centered P Y)) := by
  intro i j
  have a := close_zero mn mom rs i j
  have b := close_trimmed rs g mn (B:=4) (by norm_num) i j
  have h := sub_nonneg.mpr hv.2
  have d := zero_le_one.trans (size_lb (n:=n) (p:=p))
  rw [scatter_line,show ((1-v)*scatter P n 0 i j + v*gram (trim Y) i j)/n - correl P i j =
    (1-v)*(scatter P n 0 i j/n - correl P i j)+v*(gram (trim Y) i j/n - correl P i j)
      by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) d).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h,abs_of_nonneg hv.1]
  linarith only [mul_le_mul_of_nonneg_left a h,mul_le_mul_of_nonneg_left b hv.1]


end Observed
end Cubic
end Osc
end HD44.Six
