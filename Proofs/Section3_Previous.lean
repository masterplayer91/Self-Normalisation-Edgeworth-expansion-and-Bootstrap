import OrdinaryCoverage
import EmpiricalHalfScatter
import EmpiricalGaussianCritical
import DoubleRankTransfer
import CubicBudget
import FactoredRows
import EmpiricalMovingFace
import EmpiricalComponentInheritance
import PairedPowerTransform
import SectionThreeCube
import EmpiricalSixthCube
import EmpiricalFittedCoefficient
import PrepivotRate
import FrozenImages
import GaussianBiasContraction
import FourMarkBudget
import GaussianLevelResponse
import EvenLevelJets
import EmpiricalSixthWidth
import PairedCentralBand
import FiniteBandInversion
import IntegratedRankJump
import ImageLiftSmooth
import AllOrderIntegral
import LargerBlock
import EmpiricalLabelledShift
import EmpiricalLinearizedMoments
import PrimitivePair
import EmpiricalUnits
import JitterWindow
import PrimitiveRowJitter

/-!
# Exact empirical bootstrap coverage, Section 3
Lean 4.19.0 with mathlib v4.19.0. The accompanying project contains the imports.
The four manuscript rates and the parts for which the analytic hypotheses are
still open are distinguished below. All statements refer to finite resampling
tables, with the procedures recomputing their denominators and using the paper's
left quantiles. No rate assumption has been added as an axiom.

The stronger ordinary upper rate drops the characteristic-function assumption.
The proof of its reduction is in OrdinaryCoverage.lean. For the fourth-order
coverage target, PrepivotRate.lean fixes the Gaussian rank of the actual centered
sample and reduces the bound to two local cdf comparisons and a same-sample
signed probability and strip. The checked row jet has a sixth-moment bound once the leave-four-out
translated fitted event has a uniformly bounded smooth continuation through
order twelve. SmoothEmpiricalRate.lean proves that step for the genuine signed
row experiment from matched primitive moments. SectionThreeCube proves the two-sided Gaussian reference result;
EmpiricalSixthCube proves the raw cube expansion before empirical fitting.
-/

noncomputable section
namespace SelfNormalized.EmpiricalManuscript
open Experiments Specification EmpiricalRankEvents EmpiricalOrdinary EmpiricalPrepivot

/-- The strengthened 3.1 statement, in rank coordinates, with no lift hypothesis. -/
theorem ordinary_third_moment_rank_equivalence (p : ℕ) [NeZero p] {η M κ K : ℝ}
    (ep : 0 < η) (eu : η ≤ 1) :
    thirdMomentRate p η M κ K ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (P : RowLaw p),
        standardRows P → momentBound P 3 M → spectralBounds P κ K →
          pivotError .directUpper η n P ≤ C / Real.sqrt (n : ℝ) := by
  unfold thirdMomentRate
  have eq (n : ℕ) [NeZero n] (P : RowLaw p) :
      uniformError P (empiricalSingle (n:=n) .upper) η = pivotError .directUpper η n P :=
    uniform_error_eq .directUpper P ep eu
  simp_rw [eq]

/-- Exact equivalence for the three smoothness-based methods. -/
theorem higher_empirical_rank_equivalences (p : ℕ) [NeZero p] {η : ℝ}
    (ep : 0 < η) (eu : η ≤ 1) (M κ K b ρ : ℝ) :
    (FixedEmpiricalRate p (fun _ _ x a => empiricalDouble .upper x η a) 4 1 η M κ K b ρ 3 ↔
      pivotRate .calibratedUpper p 4 1 η M κ K b ρ 3) ∧
    (FixedEmpiricalRate p (fun _ _ => empiricalSingle .absolute) 4 1 η M κ K b ρ 2 ↔
      pivotRate .directAbsolute p 4 1 η M κ K b ρ 2) ∧
    (FixedEmpiricalRate p (fun _ _ => prepivot) 6 2 η M κ K b ρ 4 ↔
      pivotRate .prepivotAbsolute p 6 2 η M κ K b ρ 4) :=
  ⟨rate_iff .calibratedUpper ep eu ..,rate_iff .directAbsolute ep eu ..,
    rate_iff .prepivotAbsolute ep eu ..⟩

end SelfNormalized.EmpiricalManuscript
#print axioms SelfNormalized.EmpiricalManuscript.ordinary_third_moment_rank_equivalence
#print axioms SelfNormalized.EmpiricalManuscript.higher_empirical_rank_equivalences
#print axioms SelfNormalized.EmpiricalOrdinary.ordinary_rate_from_brackets
#print axioms SelfNormalized.EmpiricalCalibration.double_fitted_coverage
#print axioms SelfNormalized.EmpiricalCube.theorem_3_3_reference
#print axioms SelfNormalized.EmpiricalPrepivot.prepivot_rate_from_local_inputs
