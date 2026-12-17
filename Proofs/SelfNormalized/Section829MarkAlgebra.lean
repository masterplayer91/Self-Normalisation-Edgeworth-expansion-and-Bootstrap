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

variable {u₁ u₂ v₁ v₂ q₁ q₂ r₁ r₂:ℂ}

theorem square_pair_bound (ag:1≤a) (vn:0≤V) (bn:0≤B)
    (uc:‖u₁-u₂‖≤a^4*V)
    (vc:‖v₁-v₂‖≤2*a^3*V)
    (vl:‖v₁‖≤B*a^6) (vr:‖v₂‖≤B*a^6):
    ‖(u₁+v₁^2/2)-(u₂+v₂^2/2)‖≤(1+2*B)*a^9*V:=by
  rw [add_sub_add_comm,←sub_div,sq_sub_sq]
  have an:=zero_le_one.trans ag
  refine (norm_add_le ..).trans ?_
  rw [norm_div,Complex.norm_ofNat,norm_mul]
  have s:‖v₁+v₂‖≤B*a^6+B*a^6:=(norm_add_le ..).trans (add_le_add vl vr)
  have z:=uc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ag (by decide:4≤9)) vn)
  rw [mul_comm ‖v₁+v₂‖]
  exact (add_le_add z (div_le_div_of_nonneg_right (mul_le_mul vc s (norm_nonneg _)
    (by positivity)) (by norm_num:(0:ℝ)≤2))).trans_eq (by ring)

theorem osc_diff_bound (ag:1≤a) (vn:0≤V) (wn:0≤W)
    (uc:‖u₁-u₂‖≤2*a*V) (vc:‖v₁-v₂‖≤a^2*V*W)
    (vl:‖v₁‖≤W) (ur:‖u₂‖=1):
    ‖u₁*v₁-u₂*v₂‖≤3*a^2*V*W:=by
  rw [show u₁*v₁-u₂*v₂=(u₁-u₂)*v₁+u₂*(v₁-v₂) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,ur,one_mul]
  have az:a≤a^2:=by simpa using pow_le_pow_right₀ ag (by decide:1≤2)
  have an:=zero_le_one.trans ag
  have e:=uc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left az (by norm_num:(0:ℝ)≤2)) vn)
  exact (add_le_add (mul_le_mul e vl (norm_nonneg _) (by positivity)) vc).trans_eq (by ring)

theorem coefficient_product_bound (ag:1≤a) (vn:0≤V) (wn:0≤W) (bn:0≤B)
    (uc:‖u₁-u₂‖≤3*a^2*V*W) (vc:‖v₁-v₂‖≤(1+2*B)*a^9*V)
    (vl:‖v₁‖≤B*a^6) (ur:‖u₂‖≤W):
    ‖u₁*v₁-u₂*v₂‖≤(1+5*B)*V*a^12*W:=by
  have an:=zero_le_one.trans ag
  rw [show u₁*v₁-u₂*v₂=(u₁-u₂)*v₁+u₂*(v₁-v₂) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul uc vl (norm_nonneg _) (by positivity))
    (mul_le_mul ur vc (norm_nonneg _) wn)).trans ?_
  have q:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ag (by decide:8≤12))
    (by positivity:0≤3*B*V*W)
  have l:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ag (by decide:9≤12))
    (by positivity:0≤(1+2*B)*V*W)
  linarith only [q,l]

#print axioms coefficient_product_bound
end SelfNormalized.TwoRunBounds.Pop
end
