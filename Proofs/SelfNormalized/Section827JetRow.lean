import SelfNormalized.Section827Taylor
import SelfNormalized.Section827JetPlane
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

theorem jet_truncation (law:runPair ν r) (hs:|s|≤u) (ht:|t|≤u^2)
    (left:‖rowDiff ν s t‖≤60000*u^3) (right:‖rowDiff ν (-s) t‖≤60000*u^3):
    JetPair jetConstant u (rowDiff ν s t) (rowDiff ν (-s) t)
      (oddSymbol s t*rowNormal s) (evenSymbol r s t*rowNormal s):=by
  have un:0≤u:=(abs_nonneg _).trans hs
  have h:60000*u^3≤jetConstant*u^3:=
    mul_le_mul_of_nonneg_right (by norm_num [jetConstant]) (by positivity)
  refine ⟨un,jet_one,left.trans h,right.trans h,?_,?_,?_,?_⟩
  · rw [norm_mul]
    exact ((mul_le_of_le_one_right (norm_nonneg _) (normal_norm s)).trans
      ((odd_price hs ht).trans (mul_le_mul_of_nonneg_right (by norm_num [jetConstant])
        (by positivity))))
  · let z:ℂ:=(rowDiff ν s t+rowDiff ν (-s) t)/2
    change ‖z‖≤_
    by_cases sm:u≤1
    · have e:‖z-evenSymbol r s t‖ ≤ (10:ℝ)^20*u^4:=
        (even_taylor law hs ht).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one un sm (by decide:4≤6)) (by positivity))
      have b:=norm_add_le (z-evenSymbol r s t) (evenSymbol r s t)
      rw [sub_add_cancel] at b
      unfold jetConstant
      linarith only [e,even_price law hs ht,b,pow_nonneg un 4]
    have t':=pow_le_pow_right₀ (le_of_not_ge sm) (by decide:3≤4)
    unfold z;rw [norm_div,Complex.norm_ofNat]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left t' (zero_le_one.trans jet_one))
    linarith only [norm_add_le (rowDiff ν s t) (rowDiff ν (-s) t),left,right,h]
  · exact normal_replace (k:=3) hs (by norm_num) (odd_price hs ht) (odd_taylor law hs ht)
  exact normal_replace (k:=4) hs (by norm_num) (even_price law hs ht) (even_taylor law hs ht)

variable [NeZero p]
theorem delta_price (law:runPair ν r) (x:Rows n p) (z:RankPlane p) (i:Fin n):
    ‖deltaArm ν x z i‖≤60000*(freqAmp z * rowAmp (x i) / √(n:ℝ))^3:=by
  have l:ν=runOneLaw ∨ ν=runTwoLaw:=law.imp And.left And.left
  have q:=scaled_row_price l x i z
  dsimp only at q
  rw [scaled_difference] at q
  exact q

theorem arm_jet (law:runPair ν r) (x:Rows n p) (z:RankPlane p) (i:Fin n):
    JetPair jetConstant (freqAmp z * rowAmp (x i) / √(n:ℝ)) (deltaArm ν x z i)
      (deltaArm ν x (flipNum z) i) (jetCubic x z i*gaussArm x z i)
      (jetQuartic r x z i*gaussArm x z i):=by
  have e:freqAmp (flipNum z)=freqAmp z:=by simp [freqAmp,flipNum]
  have k:=delta_price law x (flipNum z) i
  rw [e,deltaArm,phaseS_flip,phaseT_flip] at k
  rw [deltaArm,deltaArm,phaseS_flip,phaseT_flip]
  exact jet_truncation law (low_slots (x i) z n).1 (low_slots (x i) z n).2
    (delta_price law x z i) k

#print axioms arm_jet

end SelfNormalized.TwoRunBounds
end
