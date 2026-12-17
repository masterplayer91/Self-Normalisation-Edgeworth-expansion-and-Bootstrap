import FullSampleProgram
import FinalNestedRate
import RawOneSidedEndpoint
import NativeCalibratedAffine
open MeasureTheory Real Set
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalRankEvents EmpiricalReservoir EmpiricalEndpoint
open PolynomialBandShift (Frame)

/-- Single one-sided coverage to first signed order, on bounded standardized
population classes with a common finite lifted frequency window. The bound
is uniform before the population fourth-moment price and parent are chosen. -/
theorem signed_single_parent_program (p q:ℕ)(F:Frame (p+1) q 3){κ K η b ρ D:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0<D):
    parentProgram F κ K η b ρ D false:=by
  apply propagate_stage F kp bp r0 r1 false _ (fun J jp=>fitted_program_from_affine p q F kp Kp ep eu bp r0 r1 dp jp false
    (native_calibrated_affine p q F kp Kp ep eu bp r0 r1 dp false))
  intro t u tp u0 u1
  exact raw_sample_single F (raw_upper_program p q F (half_pos kp) (add_pos Kp (half_pos kp)) ep eu tp u0 u1)

/-- Theorem 3.2. Actual double one-sided empirical bootstrap with the
protected lower calibrated quantile, for all n ≥ 1. -/
theorem manuscript_theorem_3_2 (p:ℕ)[NeZero p]{η M κ K b ρ:ℝ}
    (ep:0<η)(eu:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1):
    FixedEmpiricalRate p (fun _ _ x a=>empiricalDouble .upper x η a) 4 1 η M κ K b ρ 3:=by
  cases p with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ p=>
    apply double_rate_from_two_programs (p+1) ep eu mp kp Kp bp r1
    · intro q F k L a c r k0 lp ap au cp r0 ru
      exact raw_upper_program p q F k0 lp ap au cp r0 ru
    · intro q F k L a c r D J k0 lp ap au cp r0 ru dp jp flag
      exact fitted_program_from_affine p q F k0 lp ap au cp r0 ru dp jp flag
        (native_calibrated_affine p q F k0 lp ap au cp r0 ru dp flag)

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.signed_single_parent_program
#print axioms SelfNormalized.EmpiricalPrice.manuscript_theorem_3_2
