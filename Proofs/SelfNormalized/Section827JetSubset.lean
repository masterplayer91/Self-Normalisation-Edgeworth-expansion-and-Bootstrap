import SelfNormalized.Section827JetPair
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

variable {B:ℝ} {f g C₃ C₄:Fin n→ℂ} {v:Fin n→ℝ}

def baseCorrection (C₃ C₄:Fin n→ℂ) (k:ℕ) (D:Finset (Fin n)):ℂ:=
  if k=1 then ∏i∈D,C₄ i else if k=2 then ∏i∈D,C₃ i else 0

def mixPair (f g:Fin n→ℂ) (D:Finset (Fin n)):ℂ:=
  ((∏i∈D,f i)+(∏i∈D,g i))/2

theorem jet_subset (bn:1≤B) (h:∀i,JetPair B (v i) (f i) (g i) (C₃ i) (C₄ i))
    (D:Finset (Fin n)) (dk:D.card=k) (kl:1≤k) (ku:k≤3):
    ‖mixPair f g D-baseCorrection C₃ C₄ k D‖ ≤
      (2*B^3)*((∏i∈D,v i^3)*(∑i∈D,v i^(4-k))):=by
  have v0:∀i,0≤v i:=fun i=>(h i).un
  have bn':0≤B:=zero_le_one.trans bn
  have t:B≤B^3:=by simpa using pow_le_pow_right₀ bn (by decide:1≤3)
  interval_cases k
  · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp dk
    simp only [mixPair,baseCorrection,Finset.prod_singleton,Finset.sum_singleton,if_true]
    refine (h i).even6.trans ?_
    rw [show (4:ℕ)-1=3 by rfl,←pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith [pow_nonneg bn' 3]) (by have:=v0 i;positivity)
  · obtain ⟨i,j,ij,rfl⟩:=Finset.card_eq_two.mp dk
    simp only [mixPair,baseCorrection,Finset.prod_insert (by simp [ij]:i∉({j}:Finset _)),
      Finset.sum_insert (by simp [ij]:i∉({j}:Finset _)),Finset.prod_singleton,Finset.sum_singleton,
      if_neg (by decide:(2:ℕ)≠1),if_true]
    have hi:=v0 i
    have hj:=v0 j
    refine ((h i).two (h j)).trans ?_
    rw [mul_assoc (2*B^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bn (by decide:2≤3)) (by norm_num)) (by positivity)
  obtain ⟨i,j,l,ij,il,jl,rfl⟩:=Finset.card_eq_three.mp dk
  simp [mixPair,baseCorrection,ij,il,jl]
  have q:=(h i).three (h j) (h l)
  have hi:=v0 i
  have hj:=v0 j
  have hl:=v0 l
  rw [norm_div,Complex.norm_ofNat,mul_assoc (f i),mul_assoc (g i),mul_assoc (v i^3),add_assoc (v i)] at q
  refine q.trans ?_
  linarith only [show 0≤B^3*(v i^3*(v j^3*v l^3))*(v i+(v j+v l)) by positivity]

#print axioms jet_subset

end SelfNormalized.TwoRunBounds
end
