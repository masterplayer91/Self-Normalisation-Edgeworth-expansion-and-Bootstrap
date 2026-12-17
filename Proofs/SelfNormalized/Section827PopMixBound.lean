import SelfNormalized.Section827PopMixGauss
import SelfNormalized.Section827PopMixSize
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open SelfNormalized.CubeDensityChart
variable [NeZero p] [NeZero n] {D κ K r:ℝ} {k:ℕ} {R:Entries p} {x:Rows n p}
theorem poly_damp (hr:|r|≤5) (kn:0≤K)
    (size:∑ i,normalizedSize x i^2≤K)
    (z:RankPlane p) (ng:‖gaussCF x z‖≤exp (-a*min (n:ℝ) (firstEnergy z))) (hk:k=1 ∨ k=2) :
    ‖polynomialLayer r x z k‖ ≤ leadCost K * √(sixthWidth x) * freqAmp z^12 *
      exp (-a*min (n:ℝ) (firstEnergy z)):=by
  have nn:0≤leadCost K * √(sixthWidth x) * freqAmp z^12:=
    mul_nonneg (mul_nonneg (leadCost_pos kn).le (sqrt_nonneg _)) (by positivity)
  obtain ⟨h4,h3⟩:=jet_leading_cost hr kn size z
  rcases hk with rfl|rfl
  · simp only [polynomialLayer,baseCorrection,if_true]
    refine (jet_product_bound _ _ _).trans ?_
    rw [pow_one]
    exact mul_le_mul h4 ng (norm_nonneg _) nn
  simp only [polynomialLayer,baseCorrection,if_neg (by decide:(2:ℕ)≠1),if_true]
  exact (jet_product_bound _ _ _).trans (mul_le_mul h3 ng (norm_nonneg _) nn)


def uniformCost (p:ℕ):ℝ:=1+2*leadCost ((p:ℝ)*2)*√(1+(p:ℝ)*8)

theorem uniformCost_pos (p:ℕ):0<uniformCost p:=by
  have e:=leadCost_pos (show 0≤(p:ℝ)*2 by positivity)
  unfold uniformCost;positivity

theorem uniform_point (cor:Correlation R κ U) (kp:0<κ)
    (dn:0≤D) (ds:D≤1) (sm:(p:ℝ)*D≤κ/2) (near:‖scatterEntry (normalizedRows x)-R‖≤D)
    (z:RankPlane p):
    ‖evenPolynomial 1 x z‖ ≤ uniformCost p * freqAmp z^12 *
      exp (-(κ/4)*min (n:ℝ) (firstEnergy z)):=by
  obtain ⟨sz,si⟩:=size_near cor ds near
  have gn:=gauss_decay cor kp dn sm near z
  have kn:0≤(p:ℝ)*2:=by positivity
  have layer (k:ℕ):=poly_damp (k:=k) (show |(1:ℝ)|≤5 by norm_num) kn sz z gn
  have l:=layer (k:=1) (Or.inl rfl)
  have r:=layer (k:=2) (Or.inr rfl)
  have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt si) (leadCost_pos kn).le)
      (show 0≤freqAmp z^12 by positivity))
      (exp_pos (-(κ/4)*min (n:ℝ) (firstEnergy z))).le
  have a:=gn.trans (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (n:=12) (freqAmp_ge z)))
  rw [evenPolynomial]
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add a (l.trans h)))
    (r.trans h)).trans_eq (by unfold uniformCost;ring))

#print axioms uniform_point
end SelfNormalized.TwoRunBounds.Pop
end
