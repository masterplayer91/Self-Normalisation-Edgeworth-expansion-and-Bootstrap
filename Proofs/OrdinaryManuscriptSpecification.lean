import OrdinaryEndpointAssembly
open MeasureTheory Set Real
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary

/-- Specialize the stronger moment-only theorem to the manuscript's older
fixed-dimensional rate predicate, in which the lifted Cramér clause is unused. -/
theorem manuscript_one_sided_of_third (p:ℕ)[NeZero p]{η M κ K:ℝ}
    (rate:thirdMomentRate p η M κ K)(b ρ:ℝ):
    FixedEmpiricalRate p (fun _ _=>empiricalSingle .upper) 3 (1/2) η M κ K b ρ 2:=by
  obtain ⟨C,Cp,h⟩:=rate
  refine ⟨C,Cp,?_⟩
  intro n inst P std mom spec _
  simpa only [Real.sqrt_eq_rpow] using h n P std mom spec
end SelfNormalized.OrdinaryCLT
