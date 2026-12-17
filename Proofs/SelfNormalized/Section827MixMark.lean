import SelfNormalized.Section827PopObserved
import SelfNormalized.Section827PopMix
import SelfNormalized.Section827JetLayers
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}


def momentSum (k:ℕ) (h f:(Fin p→ℝ)→ℂ) (x:Rows n p):ℂ:=
  ∑D∈(Finset.univ:Finset (Fin n)).powersetCard k,
    (∏ i∈D,h (x i)) * ∏i,f (x i)

theorem mark_fact (P:RowLaw p) {h f:(Fin p→ℝ)→ℂ}
    (hf:Integrable f (P:Measure (Fin p→ℝ)))
    (hi:Integrable (fun y=>h y * f y) (P:Measure (Fin p→ℝ)))
    (D:Finset (Fin n)):
    let μ:Measure (Fin p→ℝ):=P
    Integrable (fun x=>(∏ i∈D,h (x i))*∏i,f (x i)) (sample P n) ∧
    (∫x,(∏ i∈D,h (x i))*∏i,f (x i) ∂sample P n)=
      (∫y,h y * f y ∂μ)^D.card*(∫y,f y ∂μ)^(n-D.card):=by
  intro μ
  let F:=fun (i:Fin n) y=>(if i∈D then h y else 1)*f y
  let ms:∀_:Fin n,MeasureSpace (Fin p→ℝ):=fun _=>⟨μ⟩
  have sf:∀i:Fin n,@SigmaFinite _ _ (@MeasureSpace.volume _ (ms i)) :=
    fun _=>inferInstanceAs (SigmaFinite (P:Measure (Fin p→ℝ)))
  have ints (i:Fin n): Integrable (F i) μ := by
    by_cases hd:i∈D
    · simpa [F,hd] using hi
    simpa [F,hd] using hf
  have e(x:Rows n p):(∏ i∈D,h (x i))*∏i,f (x i)=∏i,F i (x i):=by
    simp only [F,Finset.prod_mul_distrib]
    simp [←Finset.prod_filter]
  simp_rw [e]
  have int1:=@Integrable.fintype_prod_dep ℂ _ (Fin n) _ (fun _=>Fin p→ℝ) F ms sf ints
  have hz:=@integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>Fin p→ℝ) F ms sf
  refine ⟨int1,hz.trans ?_⟩
  change (∏i,∫y,F i y ∂μ)=_
  rw [← Finset.prod_sdiff (Finset.subset_univ D),mul_comm]
  congr 1
  · rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hd
    simp only [F,if_pos hd]
  · have card:(Finset.univ \ D).card=n-D.card:=by
      rw [Finset.card_sdiff (Finset.subset_univ D),Finset.card_univ,Fintype.card_fin]
    rw [←card,←Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hd
    simp only [F,if_neg (Finset.mem_sdiff.mp hd).2,one_mul]

theorem moment_sum_integral (P:RowLaw p) {h f:(Fin p→ℝ)→ℂ}
    (hf:Integrable f (P:Measure (Fin p→ℝ)))
    (hi:Integrable (fun y=>h y * f y) (P:Measure (Fin p→ℝ))) (n k:ℕ):
    let μ:Measure (Fin p→ℝ):=P
    Integrable (momentSum k h f) (sample P n) ∧
    (∫x,momentSum k h f x ∂sample P n)=
      (n.choose k:ℂ)*((∫y,h y * f y ∂μ)^k*(∫y,f y ∂μ)^(n-k)):=by
  intro μ
  have pr:=fun D:Finset (Fin n)=>mark_fact P hf hi D
  unfold momentSum
  refine ⟨integrable_finset_sum _ (fun D _=>(pr D).1),?_⟩
  rw [integral_finset_sum _ (fun D _=>(pr D).1)]
  refine Eq.trans (Finset.sum_congr rfl (g:=fun _=>
    (∫y,h y * f y ∂μ)^k*(∫y,f y ∂μ)^(n-k)) ?_) ?_
  · intro D hd
    rw [(pr D).2,(Finset.mem_powersetCard.mp hd).2]
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

#print axioms moment_sum_integral

end SelfNormalized.TwoRunBounds.Pop
end
