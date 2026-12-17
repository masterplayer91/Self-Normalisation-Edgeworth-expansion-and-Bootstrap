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


theorem wave_delta (a b:ℝ):
    ‖Complex.exp ((a:ℂ)*Complex.I)-Complex.exp ((b:ℂ)*Complex.I)‖≤2*|a-b|:=by
  by_cases h:|a-b|≤1
  · have e:Complex.exp ((a:ℂ)*Complex.I)-Complex.exp ((b:ℂ)*Complex.I)=
        (Complex.exp (((a-b:ℝ):ℂ)*Complex.I)-1)*Complex.exp ((b:ℂ)*Complex.I):=by
      rw [sub_mul,one_mul,←Complex.exp_add]
      congr 2;push_cast;ring
    rw [e,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    have nn:‖(((a-b:ℝ):ℂ)*Complex.I)‖=|a-b|:=by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    simpa only [nn] using Complex.norm_exp_sub_one_le (x:=(((a-b:ℝ):ℂ)*Complex.I)) (nn.le.trans h)
  refine (norm_sub_le ..).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I]
  linarith

theorem scatter_phase_gap (z:RankPlane p) (x y:Rows n p):
    ‖scatterPhase z x -scatterPhase z y‖≤2*freqAmp z*‖nonlin x-nonlin y‖:=by
  rw [scatterPhase_sum,scatterPhase_sum,mul_assoc]
  refine (wave_delta _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [←Finset.sum_sub_distrib]
  have te:(∑j,|z.2 j|)≤freqAmp z:=le_add_of_nonneg_left (by positivity)
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right te
    (norm_nonneg _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _=>?_ )
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (slot_delta j (by decide) x y) (abs_nonneg _)

theorem exp_gap {a b:ℝ} (ha:exp a≤W) (hb:exp b≤W):
    |exp a-exp b|≤|a-b| *W:=by
  have e (r s:ℝ) (h:exp r≤W):exp r-exp s≤|r-s| *W:=by
    have u:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s-r)) (Real.exp_pos r).le
    rw [←exp_add,sub_add_cancel] at u
    refine le_trans ?_ (mul_le_mul (le_abs_self (r-s)) h (exp_pos _).le (abs_nonneg _))
    linarith only [u]
  rw [abs_le]
  have k:=e b a hb
  rw [abs_sub_comm] at k
  exact ⟨by linarith only [k],e a b ha⟩

theorem gauss_gap (z:RankPlane p)
    (gx:‖gaussCF x z‖≤W) (gy:‖gaussCF y z‖≤W):
    ‖gaussCF x z-gaussCF y z‖≤freqAmp z^2*‖nonlin x-nonlin y‖*W:=by
  have e (v:Rows n p):gaussCF v z=↑(exp (-samplePower z.1 v 2/2)):=by
    rw [sample_second z.1 v z.2,rowNormal,Real.sq_sqrt (by unfold samplePower;positivity)]
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at gx gy
  rw [e,e,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (exp_gap gx gy).trans (mul_le_mul_of_nonneg_right ?_ ((exp_pos _).le.trans gx))
  refine le_trans ?_ (gap_power z x y 2 (by decide) (by decide))
  rw [←sub_div,show ∀a b:ℝ,-a- -b= -(a-b) by intros;ring,abs_div,abs_neg,abs_of_pos (by norm_num:(0:ℝ)<2)]
  exact div_le_self (abs_nonneg _) (by norm_num)

#print axioms gauss_gap
#print axioms scatter_phase_gap
end SelfNormalized.TwoRunBounds.Pop
end
