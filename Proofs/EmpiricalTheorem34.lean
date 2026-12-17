import VerifiedFittedRate
import FixedRawCubeEndpoint
import LawClassParameters
import Section3_Proofs
open Real MeasureTheory Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalManuscript
open Experiments Specification EmpiricalPrepivot EmpiricalRankEvents EmpiricalEndpoint

/-- Theorem 3.4. Uniform coverage of the prepivoted empirical bootstrap for
the componentwise self-normalized absolute maximum, on a fixed moment,
correlation and degree-four polynomial Cramér class. -/
theorem theorem_3_4 (p:ℕ)[NeZero p]{η M κ K b ρ:ℝ}
    (ep:0<η)(eu:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1):
    FixedEmpiricalRate p (fun _ _=>prepivot) 6 2 η M κ K b ρ 4:=
  prepivot_rate_from_retained_values ep eu mp kp Kp bp r1
    (fun _ F _ dp s _ epos _=>fixed_raw_cube_endpoint F dp s epos)
    (fun _ F _ dp s _ epos _ flag=>verified_fitted_rate F dp s epos flag)

/-- Fixed-law statement in the original units. The eigenvalue, moment and
finite-frequency constants are obtained after fixing the population.
The probability in uniformError uses the exact conditional lower quantile. -/
theorem theorem_3_4_fixed_law {p:ℕ}[NeZero p](P:RowLaw p){η:ℝ}(ep:0<η)(eu:η≤1/2)
    (mean:∀i,∫x:Vec p,x i ∂(P:Measure (Vec p))=0)
    (var:∀i,0<correl P i i)
    (mom:∀i,Integrable (fun x:Vec p=>|x i/popSD P i|^(6:ℝ)) (P:Measure (Vec p)))
    (pd:∀x:Vec p,x≠0→0<∑i,∑j,x i*popCorrelation P i j*x j)
    (cramer:limsup (liftTailModulus (standardizedLaw P) 4) atTop<1):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n],uniformError P (prepivot (n:=n)) η≤C/(n:ℝ)^2:=by
  obtain ⟨M,mp,budget⟩:=finite_sixth_class P mom
  obtain ⟨κ,K,kp,Kp,spec⟩:=correlation_bounds_of_positive P pd
  obtain ⟨b,ρ,bp,_,r1,gap⟩:=(radial_cramer_iff _ _).mp cramer
  obtain ⟨C,cp,run⟩:=fixed_rate_general_variance p .prepivotAbsolute ep eu
    (theorem_3_4 p ep eu mp kp Kp bp r1)
  exact ⟨C,cp,fun n _=>by simpa [rule] using run n P mean var budget spec gap⟩

end SelfNormalized.EmpiricalManuscript
#print axioms SelfNormalized.EmpiricalManuscript.theorem_3_4
#print axioms SelfNormalized.EmpiricalManuscript.theorem_3_4_fixed_law
