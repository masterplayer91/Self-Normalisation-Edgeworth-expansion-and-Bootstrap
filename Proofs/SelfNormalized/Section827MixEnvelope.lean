import SelfNormalized.Section827MixShield
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}


variable [NeZero p] [NeZero n]

theorem shield_all (x:Rows n p):1≤shieldAll x:=by
  simpa [shieldAll] using (Finset.prod_le_prod (s:=Finset.univ) (f:=fun _=>1) (g:=fun i=>shield (x i))
    (fun _ _=>zero_le_one) (fun i _=>shield_one _))

theorem armEnvelope (x:Rows n p) (z:RankPlane p) (k:ℕ) (hk:k=1 ∨ k=2):
    ‖polynomialLayer 1 x z k‖ ≤ (n.choose k:ℝ)*(shieldAll x*freqAmp z^12):=by
  have gn:‖gaussCF x z‖≤1:=by
    rw [gaussCF,norm_prod]
    exact Finset.prod_le_one (fun _ _=>norm_nonneg _) (fun i _=>normal_norm _)
  unfold polynomialLayer
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (g:=fun _=>shieldAll x*freqAmp z^12) ?_).trans ?_)
  · intro D hd
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) gn).trans
      (show ‖baseCorrection (jetCubic x z) (jetQuartic 1 x z) k D‖≤shieldAll x*freqAmp z^12 from ?_)
    have dc:D.card≤2:=by have := (Finset.mem_powersetCard.mp hd).2;omega
    rcases hk with rfl|rfl
    · rw [baseCorrection,if_pos rfl]
      exact shield_prod x z _ (fun i=>(shield_bound x z i).2) D dc
    · rw [baseCorrection,if_neg (by decide:2≠1),if_pos rfl]
      exact shield_prod x z _ (fun i=>(shield_bound x z i).1) D dc
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem mixedEnvelope (x:Rows n p) (z:RankPlane p):
    ‖scatterPhase z x * evenPolynomial 1 x z‖≤
    (1+(n.choose 1:ℝ)+(n.choose 2:ℝ))*shieldAll x*freqAmp z^12:=by
  have gn:‖gaussCF x z‖≤1:=by
    rw [gaussCF,norm_prod]
    exact Finset.prod_le_one (fun _ _=>norm_nonneg _) (fun i _=>normal_norm _)
  have sc:‖scatterPhase z x‖=1:=by rw [scatterPhase_sum,Complex.norm_exp_ofReal_mul_I]
  have a:=gn.trans (one_le_mul_of_one_le_of_one_le (shield_all x) (one_le_pow₀ (n:=12) (freqAmp_ge z)))
  rw [norm_mul,sc,one_mul,evenPolynomial]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add a
    (armEnvelope x z _ (Or.inl rfl)))) (armEnvelope x z _ (Or.inr rfl))).trans_eq ?_)
  ring

#print axioms mixedEnvelope

end SelfNormalized.TwoRunBounds.Pop
end
