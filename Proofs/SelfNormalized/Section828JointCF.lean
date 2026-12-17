import SelfNormalized.Section828Layer
import SelfNormalized.Section828Moment
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}


variable [NeZero p] [NeZero n]

def jointEnvelope (d:ℝ) (n:ℕ) (z:RankPlane p):ℝ:=
  freqAmp z^12*exp (-d*min (n:ℝ) (firstEnergy z))

theorem residue_bound (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (z u:RankPlane p) (shape:k=1 ∧ j=4 ∨ k=2 ∧ j=3):
    let d:=doubleRate b ρ
    ‖layerResidue P n z u k‖ ≤ jointBill P d/(n:ℝ)^2*jointEnvelope d n z*jointEnvelope d n u:=by
  intro d
  have f:=doubleArm_damp gap bp ru n z u
  have f':=doubleArm_damp gap bp ru n z (flipNum u)
  have g:=doubleRef_damp gap bp ru n z u
  rw [(flip_size u).2] at f'
  rw [pair_energy] at f f' g
  obtain ⟨fg,fs⟩:=double_base_bound std hm n z u
  have fg':=(double_base_bound std hm n z (flipNum u)).1
  obtain ⟨F,F',G,FG,FS⟩:=double_mark_bound hm n z u shape
  have FG':=(double_mark_bound hm n z (flipNum u) shape).2.2.2.1
  rw [flip_ref,(flip_size u).1] at fg' FG'
  have bb:1≤mixBudget P*freqAmp z^4*freqAmp u^2:=one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (mix_budget_one hm) (one_le_pow₀ (freqAmp_ge _)))
    (one_le_pow₀ (freqAmp_ge _))
  have lb:1≤mixBudget P*freqAmp z^2*freqAmp u^4:=one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (mix_budget_one hm) (one_le_pow₀ (freqAmp_ge _)))
    (one_le_pow₀ (freqAmp_ge _))
  have rn:0≤pairEnergy n z u:=by unfold pairEnergy firstEnergy;positivity
  have rb:pairEnergy n z u≤2*n:=(add_le_add (min_le_left ..) (min_le_left ..)).trans_eq (two_mul _).symm
  have q:=pair_product shape (doubleRate_pos bp ru).le rn rb bb lb
    f f' g fg fg' fs F F' G FG FG' FS
  refine le_trans (le_trans (le_of_eq ?_) q) (pair_price hm z u (by omega : k≤2) d)
  congr 1
  simp only [layerResidue,layerMean]
  ring

/-- Joint signed comparison for the observed rank and its estimated correction.
Both frequency coordinates retain damping, including the distinct-row term. -/
theorem joint_cf_bound (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (z u:RankPlane p):
    let d:=doubleRate b ρ
    ‖jointCF P n z u‖ ≤ jointBill P d/(n:ℝ)^2*jointEnvelope d n z*jointEnvelope d n u:=by
  intro d
  rw [joint_layers hm,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  have a:=residue_bound (n:=n) std hm gap bp ru z u (k:=1) (j:=4) (Or.inl ⟨rfl,rfl⟩)
  have b:=residue_bound (n:=n) std hm gap bp ru z u (k:=2) (j:=3) (Or.inr ⟨rfl,rfl⟩)
  exact (norm_add_le ..).trans ((add_le_add a b).trans_eq (mul_two _).symm)

#print axioms joint_cf_bound

end SelfNormalized.TwoRunBounds.Pop
end
