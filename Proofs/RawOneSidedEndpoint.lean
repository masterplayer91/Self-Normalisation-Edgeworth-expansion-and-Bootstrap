import NativeRawUpperCDF
import RawFittedInversion
open MeasureTheory Real Set
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification
open PolynomialBandShift (Frame)
/-- The raw one-sided quantile calculation required at either generation of
the actual row-resampling procedure. The error is linear in the price of
the observed empirical fourth moment. -/
theorem raw_upper_program (p q:ℕ)(F:Frame (p+1) q 3){κ K η b ρ:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    rawUpperProgram F κ K η b ρ:=
  raw_program_from_fitted_cdf p q F kp Kp ep eu
    (raw_native_upper_cdf p q F kp Kp (half_pos ep) (by linarith only [ep,eu]) bp r0 r1)
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.raw_upper_program
