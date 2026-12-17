import SelfNormalized.Section827CombLead
import SelfNormalized.Section827CombIntegral
import SelfNormalized.Section827JetAffine
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p : ℕ} {K:ℝ}
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable {r s t u a:ℝ}

variable {m:ℕ} {U δ:ℝ} {g g₁ g₂:RankPlane p→ℂ}

/-- The two correction layers, excluding the leading Gaussian transform. -/
def jetAdjustment (g:RankPlane p→ℂ) (r:ℝ) (x:Rows n p):ℝ :=
  (∫z,g z*(polynomialLayer r x z 1+polynomialLayer r x z 2)).re

def adjustCost (K a U:ℝ) (m:ℕ):ℝ:= (2*leadCost K)*(U*(expCost a m+1))

theorem adjustCost_pos (kn:0≤K) (ap:0<a) (up:0<U) (m:ℕ) : 0<adjustCost K a U m:=by
  have h:=leadCost_pos kn
  have e:=expCost_pos ap m
  unfold adjustCost
  positivity

variable [NeZero n] [NeZero p] {x:Rows n p}

theorem jet_adjust (kn:0≤K) (size:∑ i,normalizedSize x i^2≤K)
    (damp:PathDamping (rawFeature p 4) a x) (ap:0<a) (un:0≤U)
    (wt:spectralWeight volume a m n U g) (hr:|r|≤5) :
    Integrable (fun z=>g z*(polynomialLayer r x z 1+polynomialLayer r x z 2)) volume ∧
    |jetAdjustment g r x|≤adjustCost K a U m*√(sixthWidth x):=by
  have nn:=leadCost_pos kn
  let f:=fun z=>polynomialLayer r x z 1+polynomialLayer r x z 2
  have mf:Measurable f:=((polynomial_cont x r 1).add (polynomial_cont x r 2)).measurable
  let B:=2*leadCost K*√(sixthWidth x)
  have bd (z:RankPlane p) :
      ‖f z‖ ≤ B * freqAmp z^12 * exp (-a*min (n:ℝ) (firstEnergy z)):=by
    have t₁:=polynomial_price hr kn size damp ap z (k:=1) (Or.inl rfl)
    have t₂:=polynomial_price hr kn size damp ap z (k:=2) (Or.inr rfl)
    exact (norm_add_le ..).trans ((add_le_add t₁ t₂).trans_eq (by unfold B; ring))
  have bn:0≤B:=by unfold B; positivity
  obtain ⟨hi,t⟩:=comb_integral ap un bn wt mf bd
  refine ⟨hi,?_⟩
  unfold jetAdjustment
  refine ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)).trans ?_
  exact t.trans_eq (by unfold B adjustCost; ring)

theorem jet_adjust_affine (kn:0≤K) (size:∑ i,normalizedSize x i^2≤K)
    (damp:PathDamping (rawFeature p 4) a x) (ap:0<a) (un:0≤U)
    (wt:spectralWeight volume a m n U g):
    (8*jetAdjustment g 3 x-5*jetAdjustment g (21/5) x)/3=jetAdjustment g 1 x:=by
  let f:=fun (r:ℝ) (z:RankPlane p)=>g z*(polynomialLayer r x z 1+polynomialLayer r x z 2)
  have i(r:ℝ)(h:|r|≤5):Integrable (f r) volume:=(jet_adjust kn size damp ap un wt h).1
  have diff (z):8*f 3 z - 5*f (21/5) z = 3*f 1 z := by
    have hh:=polynomial_affine x z
    unfold evenPolynomial at hh
    unfold f
    linear_combination 3 * g z * hh
  have eq:(∫z,8*f 3 z-5*f (21/5) z)=(∫z,3*f 1 z):=by
    exact integral_congr_ae (ae_of_all _ diff)
  rw [integral_sub ((i 3 (by norm_num)).const_mul _) ((i (21/5) (by rw [abs_of_pos (by positivity)]; norm_num)).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at eq
  have re:=congrArg Complex.re eq
  norm_num [Complex.mul_re] at re
  unfold f at re
  unfold jetAdjustment
  linarith only [re]

theorem jet_adjust_lip (kn:0≤K) (size:∑ i,normalizedSize x i^2≤K)
    (damp:PathDamping (rawFeature p 4) a x) (ap:0<a) (un:0≤U)
    (wt₁:spectralWeight volume a m n U g₁) (wt₂:spectralWeight volume a m n U g₂)
    (hr:|r|≤5) (dn:0≤δ) (diff:spectralWeight volume a m n (U*δ) (fun z=>g₁ z-g₂ z)) :
    |jetAdjustment g₁ r x-jetAdjustment g₂ r x|≤adjustCost K a U m*√(sixthWidth x)*δ:=by
  have h:=(jet_adjust kn size damp ap (mul_nonneg un dn) diff hr).2
  simp only [jetAdjustment,sub_mul] at h
  rw [integral_sub (jet_adjust kn size damp ap un wt₁ hr).1
    (jet_adjust kn size damp ap un wt₂ hr).1,Complex.sub_re] at h
  exact h.trans_eq (by unfold adjustCost; ring)

#print axioms jet_adjust
#print axioms jet_adjust_affine
#print axioms jet_adjust_lip

end SelfNormalized.TwoRunBounds
end
