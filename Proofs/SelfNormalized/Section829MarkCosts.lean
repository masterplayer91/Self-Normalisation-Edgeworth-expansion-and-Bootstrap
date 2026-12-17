import SelfNormalized.Section829MarkPowers
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
open SelfNormalized.CubeDensityChart
variable {x y d₀:Rows n p} {D K J A W:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}


def markDecay (κ:ℝ) (n:ℕ) (z:RankPlane p):ℝ:=exp (-(κ/4)*min (n:ℝ) (firstEnergy z))

structure MarkSafe (κ:ℝ) (x:Rows n p) [NeZero p]:Prop where
  size:∑i,normalizedSize x i^2≤(p:ℝ)*2
  width:sixthWidth x≤1+(p:ℝ)*8
  damp:∀z,‖gaussCF x z‖≤markDecay κ n z

theorem MarkSafe.of_shift [NeZero p] [NeZero n]
    (cor:Correlation (correl P) κ U) (kp:0<κ)
    (dp:0<D) (ds:4*D≤1/2) (sm:36*(p:ℝ)*(4*D)≤κ/2)
    (hd:d₀∉badScatter P n D) (hx:‖shift d₀ x‖≤3*D):MarkSafe κ x:=by
  have e:‖scatterEntry (normalizedRows x)-scatterEntry (normalizedRows d₀)‖≤3*D:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have s:=(norm_le_pi_norm (shift d₀ x) (quadraticSlot i j)).trans hx
    simp only [shift,Pi.sub_apply,point_scatter] at s
    exact s
  have d:‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3:=not_not.mp hd
  have near:‖scatterEntry (normalizedRows x)-correl P‖≤4*D:=
    (norm_sub_le_norm_sub_add_norm_sub _ (scatterEntry (normalizedRows d₀)) _).trans
      ((add_le_add e d).trans (by linarith))
  obtain ⟨sz,wi⟩:=size_near cor (by linarith) near
  have sm':(p:ℝ)*(4*D)≤κ/2:=by linarith [show 0≤(p:ℝ)*D by positivity]
  exact ⟨sz,wi,gauss_decay cor kp (by positivity) sm' near⟩

variable [NeZero p] [NeZero n]
theorem jet_leading_six (hr:|r|≤5) (kn:0≤K)
    (size:∑ i,normalizedSize x i^2≤K) (z:RankPlane p):
    (∑i,‖jetQuartic r x z i‖) ≤ leadCost K * √(sixthWidth x) * freqAmp z^6 ∧
    (∑i,‖jetCubic x z i‖)^2 ≤ leadCost K * √(sixthWidth x) * freqAmp z^6:=by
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
    exact mul_le_mul h4 (pow_le_pow_right₀ ge (by decide:4≤6)) (by positivity) nn
  have bound (i:Fin n):‖jetCubic x z i‖≤(2*b i^3)*freqAmp z^3:=by
    exact (odd_price (t i).1 (t i).2).trans_eq (by ring)
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bound i)
  rw [←Finset.sum_mul,←Finset.mul_sum] at h
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [mul_pow,mul_pow,show (2:ℝ)^2=4 by norm_num,←pow_mul]
  exact mul_le_mul h3 (pow_le_pow_right₀ ge (by decide:3*2≤6)) (by positivity) nn


#print axioms jet_leading_six
#print axioms MarkSafe.of_shift
end SelfNormalized.TwoRunBounds.Pop
end
