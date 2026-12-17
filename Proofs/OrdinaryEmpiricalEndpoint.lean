import ConditionalLinearClosed
import OrdinaryManuscriptSpecification
open MeasureTheory Real
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary

/-- Theorem 3.1. For a fixed positive dimension, uniformly over the standardized
third-moment and spectral class, the exact centered empirical bootstrap for
the one-sided maximum has central-level coverage error at most C / sqrt n.
No atom, density, or Cramér condition is imposed on the observations. -/
theorem ordinary_empirical_third_moment (p:ℕ)[NeZero p]{η M κ K:ℝ}
    (ep:0<η)(el:η≤1/2)(M0:0≤M)(kp:0<κ)(Kp:0<K):
    thirdMomentRate p η M κ K:=by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p =>
    obtain ⟨V,Vp,fit⟩:=primitive_conditional_linear p ep el kp Kp M0
    exact endpoint_from_conditional (p+1) M0 kp Kp ep el Vp.le fit

/-- Theorem 3.1 in the pre-existing manuscript FixedEmpiricalRate definition.
The stronger third-moment-only version is the theorem above. -/
theorem manuscript_theorem_3_1 (p:ℕ)[NeZero p]{η M κ K:ℝ}
    (ep:0<η)(el:η≤1/2)(M0:0≤M)(kp:0<κ)(Kp:0<K)(b ρ:ℝ):
    FixedEmpiricalRate p (fun _ _=>empiricalSingle .upper) 3 (1/2) η M κ K b ρ 2:=
  manuscript_one_sided_of_third p (ordinary_empirical_third_moment p ep el M0 kp Kp) b ρ
end SelfNormalized.OrdinaryCLT
#print axioms SelfNormalized.OrdinaryCLT.ordinary_empirical_third_moment
#print axioms SelfNormalized.OrdinaryCLT.manuscript_theorem_3_1
