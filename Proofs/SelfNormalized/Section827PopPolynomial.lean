import SelfNormalized.Section827PopResult
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

theorem lin_flip (n:ℕ) (z:RankPlane p) (x:Fin p→ℝ):
    lin n (flipNum z) x= -lin n z x:=by
  simp [lin,flipNum,neg_div]

theorem base_flip (P:RowLaw p) (n:ℕ) (z:RankPlane p):
    base P n (flipNum z)=base P n z:=by
  have e:variance P n (flipNum z)=variance P n z:=by
    simp only [variance,lin_flip,neg_sq]
  rw [base,e];rfl

def evenStep (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℂ:=
  (actual P n z+actual P n (flipNum z))/2-base P n z
def oddStep (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℂ:=
  (actual P n z-actual P n (flipNum z))/2

/-- Gaussian reference and the principal single-row and distinct-pair terms. -/
def mainTerms (n:ℕ) (g e o:ℂ):ℂ:=
  g^n+(n:ℂ)*e*g^(n-1)+(n.choose 2:ℂ)*o^2*g^(n-2)

/-- Every omitted product contains at least two even increments or
one even increment and two odd increments. -/
def otherTerms (n:ℕ) (g e o:ℂ):ℂ:=
  (n.choose 2:ℂ)*e^2*g^(n-2)+(n.choose 3:ℂ)*(e^3+3*e*o^2)*g^(n-3)

theorem partial_parity (n:ℕ) (g e o:ℂ):
    (partialSum n (g+e+o) g + partialSum n (g+e-o) g)/2=
      mainTerms n g e o+otherTerms n g e o:=by
  simp [partialSum,step,blend,Finset.sum_range_succ,mainTerms,otherTerms]
  ring

theorem parity (P:RowLaw p) (n:ℕ) (z:RankPlane p):
    (approx P n z+approx P n (flipNum z))/2=
      mainTerms n (base P n z) (evenStep P n z) (oddStep P n z)+
      otherTerms n (base P n z) (evenStep P n z) (oddStep P n z):=by
  have p:=partial_parity n (base P n z) (evenStep P n z) (oddStep P n z)
  have e:base P n z+evenStep P n z+oddStep P n z=actual P n z:=by
    unfold evenStep oddStep;ring
  have o:base P n z+evenStep P n z-oddStep P n z=actual P n (flipNum z):=by
    unfold evenStep oddStep;ring
  rw [e,o] at p
  unfold approx
  rw [base_flip]
  exact p

#print axioms parity
end SelfNormalized.TwoRunBounds.Pop
end
