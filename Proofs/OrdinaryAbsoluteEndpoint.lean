import BoundedEmpiricalCubeEndpoint
open MeasureTheory Real Set
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification EmpiricalEndpoint EmpiricalRankEvents

/-- Theorem 3.3, ordinary centered empirical bootstrap for the two-sided
maximum.  The genuine original resampling coverage, uniform over all central
levels and all admissible row laws, has order 1/n. -/
theorem manuscript_theorem_3_3 (p:ℕ)[NeZero p]{η M κ K b ρ:ℝ}
    (ep:0<η)(eh:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1):
    FixedEmpiricalRate p (fun _ _=>empiricalSingle .absolute) 4 1 η M κ K b ρ 2:=by
  cases p with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ p=>
    apply quartic_coverage_from_bounded (p+1) 2 .directAbsolute ep eh mp kp Kp bp r1
    intro D U k L c r dp up k0 L0 cp r0 rl
    exact bounded_abs_empirical_endpoint p ep eh up k0 L0 cp r0 rl dp
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.manuscript_theorem_3_3
