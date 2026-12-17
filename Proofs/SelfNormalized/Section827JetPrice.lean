import SelfNormalized.Section827JetRow
import SelfNormalized.Section827JetAffine
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap momentBound)
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u a b K H M U C L ρ η κ : ℝ}

variable [NeZero p] [NeZero n] {x:Rows n p}

def evenCost (K:ℝ):ℝ:=2*jetConstant^3*combCost K

omit [NeZero n] [NeZero p] in
theorem evenCost_pos (kn:0≤K):0<evenCost K:=
  mul_pos (by unfold jetConstant; positivity) (combCost_pos kn)

theorem layer_price (law:runPair ν r) (damp:PathDamping (rawFeature p 4) a x)
    (ap:0<a) (kn:0≤K) (size:∑i,normalizedSize x i^2≤K)
    (z:RankPlane p) (kl:1≤k) (kh:k≤3):
    ‖evenLayer ν x z k-polynomialLayer r x z k‖ ≤
      evenCost K*sixthWidth x*freqAmp z^12*exp (-a*min (n:ℝ) (firstEnergy z)):=by
  let v:=fun i=>freqAmp z*rowAmp (x i)/√(n:ℝ)
  let F:=fun D:Finset (Fin n)=>(∏i∈D,v i^3)*(∑i∈D,v i^(4-k))
  let A:=2*jetConstant^3
  have an:0≤A:=by unfold A jetConstant;positivity
  let e:=exp (-a*min (n:ℝ) (firstEnergy z))
  have en:0≤e:=(exp_pos _).le
  let S:=(Finset.univ:Finset (Fin n)).powersetCard k
  rw [evenLayer,polynomialLayer,←Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans (b:=∑D∈S,A*F D*e) (Finset.sum_le_sum ?_) ?_)
  · intro D hD
    have dk: D.card=k:=(Finset.mem_powersetCard.mp hD).2
    rw [←marked_normal,←sub_mul,norm_mul]
    have m:=jet_subset jet_one (arm_jet law x z) D dk kl kh
    exact mul_le_mul m (normalRest_decay damp ap D (by omega) z) (norm_nonneg _) ((norm_nonneg _).trans m)
  rw [←Finset.sum_mul,←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (comb_freq kn size z kl kh) an) en).trans_eq ?_
  change A*(combCost K*sixthWidth x*freqAmp z^12)*e=
    (A*combCost K*sixthWidth x*freqAmp z^12)*e
  ring

/-- Only two polynomial layers survive reflection. In particular,
the omitted three-row layer is bounded at the sixth-moment scale. -/
theorem even_remainder (law:runPair ν r) (damp:PathDamping (rawFeature p 4) a x)
    (ap:0<a) (kn:0≤K) (size:∑i,normalizedSize x i^2≤K) (z:RankPlane p):
    ‖evenTransform ν x z-evenPolynomial r x z‖ ≤
      (3*evenCost K*sixthWidth x)*freqAmp z^12*exp (-a*min (n:ℝ) (firstEnergy z)):=by
  have l:=layer_price law damp ap kn size z (k:=1) (by decide) (by decide)
  have m:=layer_price law damp ap kn size z (k:=2) (by decide) (by decide)
  have h:=layer_price law damp ap kn size z (k:=3) (by decide) (by decide)
  rw [polynomial_three,sub_zero] at h
  rw [show evenTransform ν x z-evenPolynomial r x z=
    (evenLayer ν x z 1-polynomialLayer r x z 1)+
    (evenLayer ν x z 2-polynomialLayer r x z 2)+evenLayer ν x z 3 by
      rw [even_transform_layers,evenPolynomial];ring]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add l m)) h).trans_eq ?_)
  ring

#print axioms even_remainder

end SelfNormalized.TwoRunBounds
end
