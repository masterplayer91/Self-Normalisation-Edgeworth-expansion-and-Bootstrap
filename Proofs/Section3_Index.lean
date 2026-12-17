import Theorem37Complete
import EmpiricalTheorem34
import Proposition36
import CanonicalRankSymbol
import CompactSymbolRank
import GlobalScatterQuantile
import ManyRetainedChart
import NativeRetainedPrices
import ProductMarkPrice
import RawCubeFiniteBandRate
import RawCubicOperator
import RawQuarticWordPrice
import SixthSmoothReplacement
import SmallAmplitudeAxes
import SmallCapWindow
import SpectralRankCharts
import ThreeClassPrepivot
import TwoSmallFitWindows
import UniformPlainPrices
import PrepivotOuterLaw
import Section3_Proofs
import Section3_Previous
import CenteredFaceRows
import CompactReferenceIdentity
import CubePhysicalMarks
import FixedLawEmpiricalRates
import FrozenRankCrossing
import LiftDegreeScales
import LowerDegreeNative
import ManuscriptBiasCoefficient
import MarkedCountPoisson
import OpUnconditionalFittedRows
import PrimitiveReservoir
import RawCubeFourthMoment
import SignedDesmoothing
import SixthCoverageReduction

section
/-! The command below traverses the kernel declarations for every public theorem
in the companion and rejects any dependency outside the standard Lean axioms. -/
open Lean in
run_cmd
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (nm, ci) =>
    if `SelfNormalized |>.isPrefixOf nm then
      match ci with
      | .thmInfo _ => some nm
      | _ => none
    else none
  let (_, report) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in report.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom dependency {ax}"
  logInfo m!"Kernel dependency check passed for {names.length} theorem declarations."
end
