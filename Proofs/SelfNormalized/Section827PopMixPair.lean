import SelfNormalized.Section827PopMixLocal
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

theorem mix_aux {f j:ℂ} {k:ℕ} (hs:|s|≤u) (ht:|t|≤u^2)
    (p:‖j‖≤2*u^k) (e:‖f-j‖≤96*u^(k+2)):
    ‖f-j*mixArm s t‖≤jetConstant*u^(k+2):=by
  have un:0≤u:=(abs_nonneg _).trans hs
  rw [show f-j*mixArm s t=f-j+j*(1-mixArm s t) by ring]
  refine (norm_add_le ..).trans ((add_le_add e ?_).trans
    (show 96*u^(k+2)+2*u^k*(16*u^2)≤jetConstant*u^(k+2) by
      rw [pow_add];unfold jetConstant;linarith only [mul_nonneg (pow_nonneg un k) (sq_nonneg u)]))
  rw [norm_mul]
  exact mul_le_mul p (mixArm_cost hs ht) (norm_nonneg _) (by positivity)

/-- The population contrast has precisely the r=1 cubic and quartic symbols,
after deleting the centered linear term before integration. -/
theorem mix_pair (hs:|s|≤u) (ht:|t|≤u^2):
    JetPair jetConstant u (mixDelta s t) (mixDelta (-s) t)
      (oddSymbol s t*mixArm s t) (evenSymbol 1 s t*mixArm s t):=by
  have un:0≤u:=(abs_nonneg _).trans hs
  have h:80*u^3≤jetConstant*u^3:=
    mul_le_mul_of_nonneg_right (by norm_num [jetConstant]) (by positivity)
  have left:=mix_left hs ht
  have right:=mix_left (s:=-s) (by rwa [abs_neg]) ht
  obtain ⟨ea,eb⟩:=mix_taylor hs ht
  have je:=mix_even_price hs t
  refine ⟨un,jet_one,left.trans h,right.trans h,?_,?_,?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mixArm_le s t)).trans
      ((odd_price hs ht).trans (mul_le_mul_of_nonneg_right (by norm_num [jetConstant]) (by positivity)))
  · by_cases sm:u≤1
    · have e:=pow_le_pow_of_le_one un sm (by decide:4≤6)
      have c:=norm_add_le ((mixDelta s t+mixDelta (-s) t)/2-evenSymbol 1 s t) (evenSymbol 1 s t)
      rw [sub_add_cancel] at c
      unfold jetConstant
      linarith only [eb,e,je,c,pow_nonneg un 4]
    have t':=pow_le_pow_right₀ (le_of_not_ge sm) (by decide:3≤4)
    rw [norm_div,Complex.norm_ofNat]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left t' (zero_le_one.trans jet_one))
    linarith only [norm_add_le (mixDelta s t) (mixDelta (-s) t),left,right,h]
  · exact mix_aux (k:=3) hs ht (odd_price hs ht) (ea.trans (mul_le_mul_of_nonneg_right
      (by norm_num) (by positivity)))
  exact mix_aux (k:=4) hs ht (je.trans (by linarith [pow_nonneg un 4])) eb

#print axioms mix_pair
end SelfNormalized.TwoRunBounds.Pop
end
