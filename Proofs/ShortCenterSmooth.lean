import ShortCenterJet
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}
open RowCoefficient
open scoped ContDiff

theorem dirs_smooth (F : E r p → ℝ) (sm : ContDiffOn ℝ ∞ F U)
    (vs : List (E r p)) : ContDiffOn ℝ ∞ (dirs F vs) U := by
  induction vs with
  | nil => exact sm
  | cons v vs ih =>
    exact (ih.fderiv_of_isOpen isOpen_U (m:=∞) (by simp)).clm_apply contDiffOn_const

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.dirs_smooth
