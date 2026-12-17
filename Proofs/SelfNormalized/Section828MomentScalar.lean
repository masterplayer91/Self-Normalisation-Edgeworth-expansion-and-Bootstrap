import SelfNormalized.Section827PopMixJet
import SelfNormalized.Section827TubeWeight
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p j k : ℕ} {M s t v : ℝ} {P : RowLaw p}

/-- A first-order difference and an even second difference of a wave
and its Gaussian counterpart, on both sides of the unit ball. -/
theorem wave_pair_cost (hs:|s|≤v) (ht:|t|≤v^2):
    let f:=fun a:ℝ=>Complex.exp (↑(a+t)*Complex.I)
    ‖f s-mixArm s t‖≤81*v ∧
    ‖f s+f (-s)-2*mixArm s t‖≤200*v^4 ∧
    ‖f s+f (-s)-2*mixArm s t‖≤200*v^2:=by
  intro f
  have vn:0≤v:=(abs_nonneg _).trans hs
  by_cases small:v≤1
  · have eq:f s-mixArm s t=mixDelta s t+(s:ℂ)*Complex.I:=by
      unfold mixDelta f;ring
    have odd:‖f s-mixArm s t‖≤81*v:=by
      rw [eq]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
      linarith only [hs,mix_left hs ht,pow_le_of_le_one vn small (by decide:3≠0)]
    have e:f s+f (-s)-2*mixArm s t=
        2*(((mixDelta s t+mixDelta (-s) t)/2-evenSymbol 1 s t)+evenSymbol 1 s t):=by
      simp only [f,mixDelta,mixArm,rowNormal,neg_sq,Complex.ofReal_neg]
      ring
    have even:‖f s+f (-s)-2*mixArm s t‖≤200*v^4:=by
      rw [e,norm_mul,Complex.norm_ofNat]
      refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by norm_num: (0:ℝ)≤2)).trans ?_
      have r:v^6≤v^4:=pow_le_pow_of_le_one vn small (by decide)
      linarith only [r,(mix_taylor hs ht).2,mix_even_price hs t,pow_nonneg vn 4]
    exact ⟨odd,even,even.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one vn small (by decide)) (by norm_num))⟩
  have large:1≤v:=le_of_not_ge small
  have nf(a):‖f a‖=1:=Complex.norm_exp_ofReal_mul_I _
  have odd:‖f s-mixArm s t‖≤81*v:=(norm_sub_le ..).trans
    (by linarith only [nf s,mixArm_le s t,large])
  have even:‖f s+f (-s)-2*mixArm s t‖≤4:=by
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,Complex.norm_ofNat]
    linarith only [norm_add_le (f s) (f (-s)),nf s,nf (-s),mixArm_le s t]
  exact ⟨odd,even.trans (by linarith only [one_le_pow₀ large (n:=4)]),
    even.trans (by linarith only [one_le_pow₀ large (n:=2)])⟩

/-- At degree zero, subtracting the unweighted linear term is essential.
The other arm is within second order of one. -/
theorem cross_drift {a b w:ℝ} (ha:|a|≤w) (hb:|b|≤w^2) (hs:|s|≤v) (ht:|t|≤v^2):
    ‖mixArm a b*Complex.exp (↑(s+t)*Complex.I)-mixArm a b*mixArm s t-(s:ℂ)*Complex.I‖
      ≤80*v^3+16*w^2*v:=by
  rw [show mixArm a b*Complex.exp (↑(s+t)*Complex.I)-mixArm a b*mixArm s t-(s:ℂ)*Complex.I =
      mixArm a b*mixDelta s t-(1-mixArm a b)*((s:ℂ)*Complex.I) by unfold mixDelta;ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  have vn:0≤v:=(abs_nonneg _).trans hs
  have wn:0≤w:=(abs_nonneg _).trans ha
  exact (add_le_add (mul_le_mul (mixArm_le a b) (mix_left hs ht) (norm_nonneg _) zero_le_one)
    (mul_le_mul (mixArm_cost ha hb) hs (abs_nonneg _) (by positivity))).trans_eq (by ring)

end SelfNormalized.TwoRunBounds.Pop
end
