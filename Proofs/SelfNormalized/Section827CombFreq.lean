import SelfNormalized.Section827Comb
import SelfNormalized.Section827CombIntegral
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p : ℕ} {K:ℝ}

/-- A frequency dilation of all marked products has total degree
3 k + (4−k). Hence the twelfth-degree spectral budget suffices. -/
theorem comb_freq [NeZero n] [NeZero p] {x:Rows n p} (kn:0≤K)
    (size:∑ i, normalizedSize x i^2≤K) (z:RankPlane p) {k:ℕ} (kl:1≤k) (kh:k≤3) :
    let b:=fun i=>freqAmp z * rowAmp (x i)/√(n:ℝ)
    (∑ D∈(Finset.univ:Finset (Fin n)).powersetCard k,(∏ i∈D,b i^3)*(∑ i∈D,b i^(4-k))) ≤
      combCost K * sixthWidth x * freqAmp z^12:=by
  intro b
  let c:=fun i=>rowAmp (x i)/√(n:ℝ)
  have orig:
      (∑ D∈(Finset.univ:Finset (Fin n)).powersetCard k,(∏ i∈D,c i^3)*(∑ i∈D,c i^(4-k))) ≤
      combCost K * sixthWidth x:=by
    interval_cases k
    · exact comb_one kn size
    · exact comb_two kn size
    simpa only [c,show 4-3=1 by decide,pow_one] using comb_three kn size
  have ge:=freqAmp_ge z
  have fn:0≤freqAmp z:=zero_le_one.trans ge
  have mul(i):b i=freqAmp z*c i:=(mul_div_assoc ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right orig (by positivity:0≤freqAmp z^12))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro D hd
  have card:D.card=k:=(Finset.mem_powersetCard.mp hd).2
  simp only [mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_const,
    card,←Finset.mul_sum]
  have cn(i):0≤c i:=div_nonneg (rowAmp_nn _) (sqrt_nonneg _)
  have nn:0≤(∏i∈D,c i^3)*(∑i∈D,c i^(4-k)):=mul_nonneg
    (Finset.prod_nonneg (fun i _=>pow_nonneg (cn i) _))
    (Finset.sum_nonneg (fun i _=>pow_nonneg (cn i) _))
  have h:=pow_le_pow_right₀ ge (by omega:3*k+(4-k)≤12)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h nn)
  rw [pow_add,pow_mul]
  exact le_of_eq (by ring)

#print axioms comb_freq
#print axioms comb_integral

end SelfNormalized.TwoRunBounds
end
