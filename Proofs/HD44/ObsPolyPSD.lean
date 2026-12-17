import HD44.ObsPolyClose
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


/-- Positive semidefiniteness before interpolation, proved under clipping
without requiring moments or any rank condition on the full correlation. -/
theorem square_identity (P : RowLaw p) (z : Vec p) :
    (∑ i,∑ j, z i*(scatter P n 0 i j*z j)) =
      (n:ℝ) * ∫ x,(∑ i,z i * clip n x i)^2 ∂(P:Measure (Vec p)) := by
  have ee (x : Vec p) : (∑ i,z i*clip n x i)^2 =
      ∑ i,∑ j,z i*((clip n x i * clip n x j)*z j) := by
    rw [pow_two,sum_mul]
    apply sum_congr rfl;intro i _
    rw [mul_sum]
    apply sum_congr rfl;intro j _
    ring
  have t (i j : Fin p) (_ : j ∈ univ) :
      Integrable (fun x => z i*((clip n x i*clip n x j)*z j)) (P:Measure (Vec p)) :=
    ((clip_int P i j).mul_const _).const_mul _
  simp_rw [ee]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (t i)),mul_sum]
  apply sum_congr rfl;intro i _
  rw [integral_finset_sum _ (t i),mul_sum]
  apply sum_congr rfl;intro j _
  rw [integral_const_mul,integral_mul_const,scatter_zero]
  ring

theorem square_sample (D : Rows m p) (z : Vec p) :
    (∑ i,∑ j,z i*(gram D i j*z j)) = ∑ l,(∑ i,z i*D l i)^2 := by
  simp only [gram,sum_mul,mul_sum]
  trans ∑ i,∑ l,∑ j,z i*(D l i*D l j*z j)
  · apply sum_congr rfl;intro i _;rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl;intro l _
  rw [pow_two,sum_mul]
  apply sum_congr rfl;intro i _
  rw [mul_sum]
  apply sum_congr rfl;intro j _
  ring

theorem line_psd (P : RowLaw p) (Y : Rows n p) (hv : v ∈ unitSeg) :
    Matrix.PosSemidef (scatter P n (v • centered P Y) : Counts.Mat p) := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,scatter,corr_symm P j i]
    ring
  intro z
  change 0 ≤ dotProduct z (Matrix.mulVec (scatter P n (v • centered P Y)) z)
  have k : 0 ≤ ∑ i, ∑ j,z i*(scatter P n 0 i j*z j) := by
    rw [square_identity]
    exact mul_nonneg (Nat.cast_nonneg n) (integral_nonneg (fun _ => sq_nonneg _))
  have l : 0 ≤ ∑ i, ∑ j,z i*(gram (trim Y) i j*z j) := by
    rw [square_sample]
    exact sum_nonneg fun _ _ => sq_nonneg _
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) k) (mul_nonneg hv.1 l)).trans_eq
  simp only [dotProduct,Matrix.mulVec,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [scatter_line]
  ring

theorem line_factor (P : RowLaw p) (Y : Rows n p) (hv : v ∈ unitSeg) :
    ∃ D : Rows p p,scatter P n (v • centered P Y) = gram D := by
  have ps := line_psd P Y hv
  have sy : ps.sqrt.transpose=ps.sqrt := ps.posSemidef_sqrt.1
  have sq : ps.sqrt.transpose * ps.sqrt = scatter P n (v • centered P Y) := by
    rw [sy,ps.sqrt_mul_self]
  exact ⟨ps.sqrt,by funext i j; exact (congrFun (congrFun sq i) j).symm⟩

end Observed
end Cubic
end Osc
end HD44.Six
