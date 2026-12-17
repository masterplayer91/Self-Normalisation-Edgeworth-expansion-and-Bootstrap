import SelfNormalized.Section825RunExpansion
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

variable [NeZero p]

theorem coarse_third (ν:ProbabilityMeasure ℝ) (x:Rows n p) (z:RankPlane p):
    ‖thirdError ν x z‖ ≤ 64*(n:ℝ)^4:=by
  rw [show 64*(n:ℝ)^4=4*((n:ℝ)^4*2^4) by ring]
  apply third_price
  intro α ha
  let S:=(Finset.univ:Finset (Fin n)).powersetCard 4
  have cc:(S.card:ℝ) ≤ (n:ℝ)^4:=by
    simp only [S,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow n 4
  refine (Finset.sum_le_card_nsmul S (fun D=>‖mixedFourth ν α x D z‖) ((2:ℝ)^4) ?_).trans ?_
  swap
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right cc (by norm_num)
  intro D hD
  have hd:= (Finset.mem_powersetCard.mp hD).2
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  change ‖mixedFourth ν α x D z‖ ≤ (2:ℝ)^4
  unfold mixedFourth
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (plane_norm ν ha _ _ _ _ _ _)).trans ?_
  rw [pathDifferences,norm_prod,show (2:ℝ)^4=∏_i∈D,(2:ℝ) by rw [Finset.prod_const,hd]]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  exact (norm_sub_le ..).trans ((add_le_add (plane_norm ν h₁ _ _ _ _ _ _)
    (plane_norm ν h₀ _ _ _ _ _ _)).trans (by norm_num))

theorem coarse_integrated (law:ν=runOneLaw ∨ ν=runTwoLaw) (x:Rows n p)
    {μ:Measure (RankPlane p)} {m:ℕ} {U:ℝ} {g:RankPlane p→ℂ}
    (wt:spectralWeight μ a m n U g) :
    (∫ z,‖g z*thirdError ν x z‖ ∂μ) ≤ (n:ℝ)^(m+4)*(64*U) := by
  obtain ⟨gm,gi,gb,gs⟩:=wt
  have i := (third_integrable law x gm gi).1
  have cp:0≤64*(n:ℝ)^4:=by positivity
  refine (integral_mono i.norm (gi.const_mul (64*(n:ℝ)^4)) ?_).trans ?_
  · intro z
    change ‖g z*thirdError ν x z‖ ≤ 64*(n:ℝ)^4*(‖g z‖*freqAmp z^12)
    rw [norm_mul,mul_comm ‖g z‖]
    exact mul_le_mul (coarse_third ν x z) (le_mul_of_one_le_right (norm_nonneg _)
      (one_le_pow₀ (freqAmp_ge _))) (norm_nonneg _) cp
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left gb cp).trans_eq (by rw [pow_add];ring)

end SelfNormalized.TwoRunBounds
end
