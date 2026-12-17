import SelfNormalized.Section829MarkPoint
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 380000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
open SelfNormalized.CubeDensityChart
variable {x y d₀:Rows n p} {D K J A W:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}


theorem markJet_slice_meas (x:Rows n p):Measurable (fun z=>markJet z x):=
  eval_meas (f:=markJet) (markJet_cont n p).measurable x

theorem liftMark_meas (x:Rows n p):Measurable (fun z=>liftMark z x):=by
  have id:(fun z=>liftMark z x)=fun z=>markJet z x+scatterPhase z x*jetDiagonal x z:=by
    funext z;rw [liftMark,jetFull,mul_add,markJet]
  rw [id]
  have c:Continuous (fun z=>scatterPhase z x):=by
    simp only [scatterPhase_sum]
    fun_prop
  have d:Continuous (jetDiagonal x):=by
    unfold jetDiagonal
    refine Continuous.mul ?_ (gaussCF_cont x)
    unfold jetCubic oddSymbol phaseS phaseT
    fun_prop
  exact (markJet_slice_meas x).add ((c.mul d).measurable)

variable [NeZero n] [NeZero p]
theorem MarkSafe.lift_diag (h:MarkSafe κ x) (z:RankPlane p):
    ‖liftMark z x - markJet z x‖≤128*sixthWidth x*freqAmp z^12*markDecay κ n z:=by
  rw [liftMark,markJet,jetFull,←mul_sub,add_sub_cancel_left,norm_mul,scatterPhase_sum,
    Complex.norm_exp_ofReal_mul_I,one_mul]
  have g:=h.damp z
  rw [jetDiagonal,norm_mul,norm_div,Complex.norm_ofNat]
  refine mul_le_mul ?_ g (norm_nonneg _) (by have:=sixthWidth_pos x;positivity)
  have h(i:Fin n):‖jetCubic x z i^2‖≤4*freqAmp z^6*(rowAmp (x i)/√(n:ℝ))^6:=by
    rw [norm_pow]
    have e:‖jetCubic x z i‖≤2*(freqAmp z*rowAmp (x i)/√(n:ℝ))^3:=
      odd_price (low_slots (x i) z n).1 (low_slots (x i) z n).2
    refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq ?_
    ring
  have t:=(norm_sum_le ..).trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i))
  rw [←Finset.mul_sum] at t
  have u:=t.trans (mul_le_mul_of_nonneg_left (comb_six_direct x) (by positivity))
  refine (div_le_div_of_nonneg_right u (by norm_num:0≤(2:ℝ))).trans ?_
  rw [show 4*freqAmp z^6*(64*sixthWidth x)/2=128*sixthWidth x*freqAmp z^6 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (freqAmp_ge z) (by decide))
    (by have:=sixthWidth_pos x;positivity)


#print axioms MarkSafe.lift_diag
end SelfNormalized.TwoRunBounds.Pop
end
