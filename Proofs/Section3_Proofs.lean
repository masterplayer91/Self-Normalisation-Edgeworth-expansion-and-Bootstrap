import OrdinaryEmpiricalEndpoint
import DoubleEmpiricalEndpoint
import OrdinaryAbsoluteEndpoint
import GeneralVarianceRate

/-!
# Coverage of the empirical bootstrap for componentwise self-normalized sums

The three theorems below concern the original full sample and exact
conditional lower quantiles. All rates bound the supremum of the absolute
unconditional coverage error over the central nominal levels [η,1−η].
The dimension p is fixed and the sample size ranges over all n ≥ 1.
-/

noncomputable section
namespace SelfNormalized.EmpiricalManuscript
open Experiments Specification EmpiricalOrdinary

/-- Ordinary empirical bootstrap, one-sided maximum. The true row law may
have atoms and the theorem requires only a third marginal moment bound. -/
theorem theorem_3_1 (p:ℕ)[NeZero p]{η M κ K:ℝ}
    (ep:0<η)(el:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K):
    thirdMomentRate p η M κ K :=
  OrdinaryCLT.ordinary_empirical_third_moment p ep el mp kp Kp

/-- Double empirical bootstrap, one-sided maximum. The fourth-moment bound
and the degree-three polynomial Cramér gap are imposed on the population. -/
theorem theorem_3_2 (p:ℕ)[NeZero p]{η M κ K b ρ:ℝ}
    (ep:0<η)(el:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1):
    FixedEmpiricalRate p (fun _ _ x a=>empiricalDouble .upper x η a) 4 1 η M κ K b ρ 3 :=
  EmpiricalPrice.manuscript_theorem_3_2 p ep el mp kp Kp bp r1

/-- Ordinary empirical bootstrap, absolute maximum. The fourth-moment bound
and the degree-two polynomial Cramér gap are imposed on the population. -/
theorem theorem_3_3 (p:ℕ)[NeZero p]{η M κ K b ρ:ℝ}
    (ep:0<η)(el:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1):
    FixedEmpiricalRate p (fun _ _=>empiricalSingle .absolute) 4 1 η M κ K b ρ 2 :=
  EmpiricalCube.manuscript_theorem_3_3 p ep el mp kp Kp bp r1

/-- The three class-uniform coverage guarantees with their individual moment
and frequency parameters. Each class may use its own constant. -/
theorem theorems_3_1_to_3_3 (p:ℕ)[NeZero p]{η M₃ M₄ κ K b₂ b₃ ρ₂ ρ₃:ℝ}
    (ep:0<η)(el:η≤1/2)(m3:0≤M₃)(m4:0≤M₄)(kp:0<κ)(Kp:0<K)
    (b2:0<b₂)(b3:0<b₃)(r2:ρ₂<1)(r3:ρ₃<1):
    thirdMomentRate p η M₃ κ K ∧
    FixedEmpiricalRate p (fun _ _ x a=>empiricalDouble .upper x η a) 4 1 η M₄ κ K b₃ ρ₃ 3 ∧
    FixedEmpiricalRate p (fun _ _=>empiricalSingle .absolute) 4 1 η M₄ κ K b₂ ρ₂ 2 :=
  ⟨theorem_3_1 p ep el m3 kp Kp, theorem_3_2 p ep el m4 kp Kp b3 r3,
    theorem_3_3 p ep el m4 kp Kp b2 r2⟩

end SelfNormalized.EmpiricalManuscript

#print axioms SelfNormalized.EmpiricalManuscript.theorem_3_1
#print axioms SelfNormalized.EmpiricalManuscript.theorem_3_2
#print axioms SelfNormalized.EmpiricalManuscript.theorem_3_3
#print axioms SelfNormalized.EmpiricalManuscript.theorems_3_1_to_3_3
