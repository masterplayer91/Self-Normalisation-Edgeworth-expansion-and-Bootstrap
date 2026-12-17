import SignedRowSymbol
open MeasureTheory ProbabilityTheory Real Finset
open scoped Matrix BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion Specification FixedDimension Experiments
open ProjectedSandwich (factorLaw)
def linearEnergy (k:ℕ)(κ U:ℝ):=
  3*(1+((k:ℝ)+1)^3*3*(1+2*sqrt ((k:ℝ)/κ))^3*(1+U))

theorem signed_reference_energy {k n:ℕ}(hk:0<k)(hn:0<n)(P:RowLaw k)(A:Matrix (Fin k) (Fin k) ℝ)
    {M₃ U κ K:ℝ}(m0:0≤M₃)(u0:0≤U)(kp:0<κ)(Kp:0<K)
    (mom:momentBound P 3 M₃)(budget:M₃≤U*sqrt n)(std:standardRows P)
    (sp:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j):
    sqrt (∫x,(frozenReference P A n 0 x)^2 ∂factorLaw A)≤linearEnergy k κ U*n:=by
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have hh:1≤(n:ℝ)^(1/64:ℝ):=one_le_rpow n1 (by norm_num)
  have e:=frozen_reference_energy hk hn P A 0 (le_refl 3) m0 kp Kp mom std sp fac (le_refl 1) hh (by simp)
  let C:=((k:ℝ)+1)^3*3*(1+2*sqrt ((k:ℝ)/κ))^3
  have cp:0≤C:=by dsimp [C];positivity
  have w:0≤1+C*(1+M₃):=by positivity
  have root:sqrt (n:ℝ)≤n:=by
    have pos:0≤(n:ℝ):=Nat.cast_nonneg _
    nlinarith only [sq_sqrt pos,mul_le_mul_of_nonneg_left n1 pos,sqrt_nonneg (n:ℝ)]
  have mb:=budget.trans (mul_le_mul_of_nonneg_left root u0)
  have q:=sqrt_le_sqrt e
  rw [show frozenEnergyBudget k M₃ κ=6*(1+C*(1+M₃))^2 by dsimp [frozenEnergyBudget,C];ring,
     sqrt_mul (by norm_num : (0:ℝ)≤6),sqrt_sq w] at q
  have t:sqrt (6:ℝ)≤3:=by nlinarith only [sq_sqrt (by norm_num:(0:ℝ)≤6),sqrt_nonneg (6:ℝ)]
  have p:1+C*(1+M₃)≤(1+C*(1+U))*n:=by
    nlinarith only [mul_le_mul_of_nonneg_left mb cp,mul_le_mul_of_nonneg_left n1 cp,n1]
  apply q.trans
  exact (mul_le_mul t p w (by norm_num)).trans_eq (by dsimp [linearEnergy,C];ring)
#print axioms signed_reference_energy
end SelfNormalized.EmpiricalCube
