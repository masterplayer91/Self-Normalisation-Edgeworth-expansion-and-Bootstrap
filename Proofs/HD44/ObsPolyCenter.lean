import HD44.ObsPolyPaths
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


/-- The order-two bias is exactly the population clipping bias. -/
theorem covariance_shift (P : RowLaw p) (i j : Fin p) :
    delta P n (.cov i j) = mu n p^2 * ((n:ℝ) *
      (∫ x, clip n x i * clip n x j ∂(P:Measure (Vec p))) - (n:ℝ) * correl P i j) := by
  obtain ⟨e,h,f⟩ := two_label i j
  rw [delta_eq (e:=e) (s:=.cov i j) h.ge (by omega) (c:=-(mu n p^2)*(n*correl P i j)) ?_]
  · simp only [atom,h,f,integral_const_mul]
    ring
  intro y
  simp only [Slot.increment,v2,gram,atom,h,f,clip,trim,←mul_sum]
  ring

theorem covariance_flip (P : RowLaw p) (i j : Fin p) :
    delta P n (.cov i j) = delta P n (.cov j i) := by
  rw [covariance_shift,covariance_shift,corr_symm P j i]
  simp only [mul_comm (clip n _ j)]

theorem scatter_zero (P : RowLaw p) (i j : Fin p) :
    scatter P n 0 i j = (n:ℝ) *
    (∫ x, clip n x i * clip n x j ∂(P:Measure (Vec p))) := by
  have mp := mu_pos (n:=n) (p:=p)
  simp only [scatter,addCenter,Pi.zero_apply,add_zero,covariance_flip P j i,covariance_shift]
  field_simp
  ring

theorem scatter_line (P : RowLaw p) (Y : Rows n p) (v : ℝ) (i j : Fin p) :
    scatter P n (v • centered P Y) i j =
      (1-v)*scatter P n 0 i j + v*gram (trim Y) i j := by
  rw [←scatter_exact P Y]
  simp only [scatter,addCenter,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  ring

theorem clip_int (P : RowLaw p) (i j : Fin p) :
    Integrable (fun x => clip n x i * clip n x j) (P:Measure (Vec p)) := by
  obtain ⟨e,h,f⟩ := two_label i j
  have b := (atom_int P n h.ge (by omega)).const_mul ((mu n p^2)⁻¹)
  have mp := mu_pos (n:=n) (p:=p)
  simpa only [atom,h,f,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 mp.ne'),one_mul] using b


end Observed
end Cubic
end Osc
end HD44.Six
