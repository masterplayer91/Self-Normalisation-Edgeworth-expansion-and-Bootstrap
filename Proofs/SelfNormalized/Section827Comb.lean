import SelfNormalized.Section827CombSum
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p : ℕ} {K:ℝ}

variable [NeZero n] [NeZero p] {x:Rows n p}

theorem comb_six_direct (x:Rows n p):
    (∑i,(rowAmp (x i)/√(n:ℝ))^6) ≤ 64*sixthWidth x:=by
  have pos:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have bound (i:Fin n):rowAmp (x i)^6 ≤ 64*(1+∑j,(x i j)^6):=by
    have l:=rowAmp_nn (x i)
    unfold rowAmp at *
    have d:=row_size_six (x i)
    rcases le_total (rawSize (x i)) 1 with h|h
    · linarith only [pow_le_pow_left₀ l (by linarith:1+rawSize (x i)≤2) 6,
        show 0≤∑j,(x i j)^6 by positivity]
    linarith only [pow_le_pow_left₀ l (by linarith:1+rawSize (x i)≤2*rawSize (x i)) 6,d]
  simp_rw [div_pow]
  rw [←Finset.sum_div,show (√(n:ℝ))^6=(n:ℝ)^3 by
      rw [show (√(n:ℝ))^6=((√(n:ℝ))^2)^3 by ring, Real.sq_sqrt pos.le]]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _=>bound i) (by positivity)).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sixthWidth]
  field_simp
  ring

theorem comb_size (size:∑i,normalizedSize x i^2≤K):
    (∑i,(rowAmp (x i)/√(n:ℝ))^2) ≤ 2+2*K:=by
  have pos:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have bound (i:Fin n):(rowAmp (x i)/√(n:ℝ))^2 ≤
      2/(n:ℝ)+2*normalizedSize x i^2:=by
    rw [rowAmp,normalizedSize,div_pow,div_pow,Real.sq_sqrt pos.le]
    rw [←mul_div_assoc,←add_div]
    apply div_le_div_of_nonneg_right _ pos.le
    nlinarith only [sq_nonneg (rawSize (x i)-1)]
  refine (Finset.sum_le_sum fun i _=>bound i).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_div_cancel₀ _ pos.ne']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left size (by norm_num))

def combCost (K:ℝ):ℝ:=(2+2*K)^2*64

theorem combCost_pos (kn:0≤K):0<combCost K:=by unfold combCost;positivity

theorem comb_six (kn:0≤K) (_size:∑i,normalizedSize x i^2≤K):
    let b:=fun i=>rowAmp (x i)/√(n:ℝ)
    (∑i,b i^6) ≤ combCost K*sixthWidth x:=by
  refine (comb_six_direct x).trans (mul_le_mul_of_nonneg_right ?_ (sixthWidth_pos x).le)
  unfold combCost
  nlinarith only [kn,sq_nonneg K]

theorem comb_one (kn:0≤K) (size:∑i,normalizedSize x i^2≤K):
    let b:=fun i=>rowAmp (x i)/√(n:ℝ)
    (∑D∈(Finset.univ:Finset (Fin n)).powersetCard 1,(∏i∈D,b i^3)*(∑i∈D,b i^3)) ≤
      combCost K*sixthWidth x:=by
  intro b
  have hn(i):0≤b i:=div_nonneg (rowAmp_nn _) (sqrt_nonneg _)
  exact (mark_single hn).trans (comb_six kn size)

theorem comb_two (kn:0≤K) (size:∑i,normalizedSize x i^2≤K):
    let b:=fun i=>rowAmp (x i)/√(n:ℝ)
    (∑D∈(Finset.univ:Finset (Fin n)).powersetCard 2,(∏i∈D,b i^3)*(∑i∈D,b i^2)) ≤
      combCost K*sixthWidth x:=by
  intro b
  have hn(i):0≤b i:=div_nonneg (rowAmp_nn _) (sqrt_nonneg _)
  refine (mark_pair hn (comb_size size)).trans ?_
  refine (mul_le_mul_of_nonneg_left (comb_six_direct x) (by positivity:0≤2+2*K)).trans ?_
  rw [←mul_assoc,combCost]
  apply mul_le_mul_of_nonneg_right _ (sixthWidth_pos x).le
  nlinarith only [kn,sq_nonneg K]

theorem comb_three (kn:0≤K) (size:∑i,normalizedSize x i^2≤K):
    let b:=fun i=>rowAmp (x i)/√(n:ℝ)
    (∑D∈(Finset.univ:Finset (Fin n)).powersetCard 3,(∏i∈D,b i^3)*(∑i∈D,b i)) ≤
      combCost K*sixthWidth x:=by
  intro b
  have hn(i):0≤b i:=div_nonneg (rowAmp_nn _) (sqrt_nonneg _)
  refine (mark_triple hn (comb_size size)).trans ?_
  have _:=combCost_pos kn
  rw [combCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (comb_six_direct x) (sq_nonneg _)

#print axioms comb_six
#print axioms comb_one
#print axioms comb_two
#print axioms comb_three

end SelfNormalized.TwoRunBounds
end
