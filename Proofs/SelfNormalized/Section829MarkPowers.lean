import SelfNormalized.Section829MarkSlots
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


theorem gap_linear_slot (s:NumSpace p) (x y:Rows n p) (l k:ℕ)
    (i:degreeSlots p k) (lo:2≤l+k) (hi:l+k≤4):
    |empiricalGap x y (fun u=>rawLin s u^l*rawFeature p 4 i u)|≤
      (∑j,|s j|)^l*‖nonlin x-nonlin y‖:=by
  induction l generalizing k with
  | zero=>
    simpa only [pow_zero,one_mul] using slot_delta i (by omega) x y
  | succ l ih=>
    let f:=fun (j:degreeSlots p 1) u=>rawLin s u^l*(rawFeature p 4 j u*rawFeature p 4 i u)
    have e:(fun u=>rawLin s u^(l+1)*rawFeature p 4 i u)=fun u=>∑j,s j*f j u:=by
      funext u
      rw [pow_succ]
      unfold f rawLin
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _=>by ring
    rw [e,pow_succ',mul_assoc]
    refine gap_sum x y s f ?_
    intro j
    obtain ⟨b,eq⟩:=merge_slots j i (by omega) (by omega)
    simp only [f,eq]
    exact ih _ b (by omega) (by omega)

theorem gap_power (z:RankPlane p) (x y:Rows n p) (l:ℕ) (lo:2≤l) (hi:l≤4):
    |samplePower z.1 x l-samplePower z.1 y l|≤freqAmp z^l*‖nonlin x-nonlin y‖:=by
  have le:(∑j,|z.1 j|)≤freqAmp z:=(le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (by positivity))
  suffices h:|empiricalGap x y (fun u=>rawLin z.1 u^l)|≤(∑j,|z.1 j|)^l*‖nonlin x-nonlin y‖ from
    h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) le _) (norm_nonneg _))
  cases l with
  | zero=>omega
  | succ l=>
    let f:=fun (j:degreeSlots p 1) u=>rawLin z.1 u^l*rawFeature p 4 j u
    have e:(fun u=>rawLin z.1 u^(l+1))=fun u=>∑j,z.1 j*f j u:=by
      funext u
      rw [pow_succ]
      unfold f rawLin
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    rw [e,pow_succ',mul_assoc]
    exact gap_sum x y _ f fun j=>gap_linear_slot _ _ _ _ _ j lo hi

def momentCross (z:RankPlane p) (x:Rows n p):ℝ:=∑j,z.2 j*sampleDirection z.1 x j

theorem gap_cross (z:RankPlane p) (x y:Rows n p):
    |momentCross z x-momentCross z y|≤freqAmp z^2*‖nonlin x-nonlin y‖:=by
  have le:(∑j,|z.1 j|)≤freqAmp z:=(le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (by positivity))
  have te:(∑j,|z.2 j|)≤freqAmp z:=le_add_of_nonneg_left (by positivity)
  rw [momentCross,momentCross,←Finset.sum_sub_distrib,sq,mul_assoc]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right te
    (mul_nonneg (zero_le_one.trans (freqAmp_ge _)) (norm_nonneg _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _=>?_ )
  rw [←mul_sub,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have g:=gap_linear_slot z.1 x y 1 2 j (by decide) (by decide)
  simp only [pow_one] at g
  exact g.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))

#print axioms gap_cross
#print axioms gap_power
end SelfNormalized.TwoRunBounds.Pop
end
