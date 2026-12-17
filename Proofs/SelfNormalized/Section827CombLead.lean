import SelfNormalized.Section827CombLeadCost
import SelfNormalized.Section827JetLayers
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p : ℕ} {K:ℝ}
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable {r s t u a:ℝ}

theorem jet_product_bound (f:Fin n→ℂ) (k:ℕ) (g:ℂ):
    ‖∑ D∈(Finset.univ:Finset (Fin n)).powersetCard k, (∏i∈D,f i)*g‖≤
      (∑i,‖f i‖)^k*‖g‖:=by
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul,norm_prod,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (select_le_power (fun i=>‖f i‖)
    (fun _=>norm_nonneg _) Finset.univ k) (norm_nonneg _)

variable [NeZero n] [NeZero p] {x:Rows n p} {k:ℕ}

theorem jet_leading_cost (hr:|r|≤5) (kn:0≤K)
    (size:∑ i,normalizedSize x i^2≤K) (z:RankPlane p):
    (∑i,‖jetQuartic r x z i‖) ≤ leadCost K * √(sixthWidth x) * freqAmp z^12 ∧
    (∑i,‖jetCubic x z i‖)^2 ≤ leadCost K * √(sixthWidth x) * freqAmp z^12:=by
  let b:=fun i=>rowAmp (x i)/√(n:ℝ)
  have bn(i):0≤b i:=div_nonneg (rowAmp_nn _) (sqrt_nonneg _)
  have ge:=freqAmp_ge z
  have fn:0≤freqAmp z:=zero_le_one.trans ge
  have nn:0≤leadCost K * √(sixthWidth x):=mul_nonneg (leadCost_pos kn).le (sqrt_nonneg _)
  obtain ⟨h4,h3⟩:=lead_moments kn size
  have t(i:Fin n):|phaseS x z i|≤freqAmp z*b i ∧ |phaseT x z i|≤(freqAmp z*b i)^2:=by
    unfold b;rw [←mul_div_assoc]
    exact low_slots (x i) z n
  constructor
  · have bound (i:Fin n):‖jetQuartic r x z i‖≤(12*b i^4)*freqAmp z^4:=by
      exact (even_symbol_uniform hr (t i).1 (t i).2).trans_eq (by ring)
    refine (Finset.sum_le_sum (fun i _=>bound i)).trans ?_
    rw [←Finset.sum_mul,←Finset.mul_sum]
    exact mul_le_mul h4 (pow_le_pow_right₀ ge (by decide:4≤12)) (by positivity) nn
  have bound (i:Fin n):‖jetCubic x z i‖≤(2*b i^3)*freqAmp z^3:=by
    exact (odd_price (t i).1 (t i).2).trans_eq (by ring)
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bound i)
  rw [←Finset.sum_mul,←Finset.mul_sum] at h
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [mul_pow,mul_pow,show (2:ℝ)^2=4 by norm_num,←pow_mul]
  exact mul_le_mul h3 (pow_le_pow_right₀ ge (by decide:3*2≤12)) (by positivity) nn

theorem polynomial_price (hr:|r|≤5) (kn:0≤K)
    (size:∑ i,normalizedSize x i^2≤K)
    (damp:PathDamping (rawFeature p 4) a x) (ap:0<a) (z:RankPlane p) (hk:k=1 ∨ k=2) :
    ‖polynomialLayer r x z k‖ ≤ leadCost K * √(sixthWidth x) * freqAmp z^12 *
      exp (-a*min (n:ℝ) (firstEnergy z)):=by
  have ng:‖gaussCF x z‖≤exp (-a*min (n:ℝ) (firstEnergy z)):=by
    simpa only [gaussCF,normalRest,Finset.sdiff_empty] using normalRest_decay damp ap ∅ (by simp) z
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

#print axioms polynomial_price

end SelfNormalized.TwoRunBounds
end
