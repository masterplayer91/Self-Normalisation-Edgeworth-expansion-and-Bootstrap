import SelfNormalized.Section821OneEnergy
import SelfNormalized.Section821OneJointGram

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open Section811.Bridge
variable {η M₆ δ:ℝ}

theorem deproject {a y:ℝ} (dp:0<δ) (ha:a∈Icc δ (1-δ)):
    |max 0 (min 1 (a+y))-(a+y)| ≤ (1/δ)*y^2:=by
  have f:=ha.1
  have g:=ha.2
  rw [one_div,inv_mul_eq_div,le_div_iff₀ dp]
  by_cases h:1≤a+y
  · rw [min_eq_left h,max_eq_right zero_le_one,abs_of_nonpos (by linarith)]
    have d:δ≤y:=by linarith
    exact mul_le_mul (by linarith) d dp.le (dp.le.trans d) |>.trans_eq (sq y).symm
  rw [min_eq_right (le_of_not_ge h)]
  by_cases z:0≤a+y
  · rw [max_eq_right z,sub_self,abs_zero,zero_mul];exact sq_nonneg _
  rw [max_eq_left (le_of_not_ge z),abs_of_nonneg (by linarith)]
  have d:δ≤ -y:=by linarith
  exact (mul_le_mul (by linarith) d dp.le (dp.le.trans d)).trans_eq (by ring)

def deprojectScale (κ U η δ L D:ℝ):=(1/δ)*((maskFactor κ U L*D)^2*sumBudget U η (exp 4))

theorem projection_error [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (ep:0<η) (dp:0<δ)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (D:Table p) (tu:|t|≤L*√(logSize n p)) (sn:0≤s) (st:s≤t)
    (cent:curve A s∈Icc η (1-η)) (mid:populationBase n P A t∈Icc δ (1-δ)):
    |projected n P A t D-affineRank n P A t D| ≤
    deprojectScale κ U η δ L (logSize n p) * gramBudget A s D:=by
  rw [deprojectScale,mul_assoc (1/δ)]
  exact (deproject dp mid).trans (mul_le_mul_of_nonneg_left
    (gram_squared data kp up ep A fac D tu sn st cent) (by positivity))

def deprojectPrice (κ U η δ L M B:ℝ):=
  deprojectScale κ U η δ L 1*sumBudget U η (exp 4)*(M+jointGramCost M B)

theorem projection_charge [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (wt:weightClass ν B) (up:0<U) (ep:0<η)
    (mn:0≤M) (dp:0<δ) (κ₀:ℝ)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A s∈Icc η (1-η)) (L:ℝ):
    Charge ((sample P n).prod (sample ν n))
      (fun z=>deprojectScale κ₀ U η δ L (logSize n p)*
        (gramBudget A s (gramDiff P z.1)+gramBudget A s (gramDiff P z.1+gramNoise id z.1 z.2)))
      (deprojectPrice κ₀ U η δ L M B*(logSize n p^2/n)):=by
  have outer:=gram_budget_charge data up ep A fac cent (sample P n) (D:=gramDiff P)
    (show 0≤M/n by positivity) (RefitGram.raw_charge data id)
  have inner₀:=gram_budget_charge data up ep A fac cent ((sample P n).prod (sample ν n))
    (D:=fun z=>gramDiff P z.1+gramNoise id z.1 z.2)
    (show 0≤jointGramCost M B/n by unfold jointGramCost;positivity) (gram_sum_charge wt data)
  have h:=((lift_charge (sample ν n) outer).add inner₀).mul
    (show 0≤deprojectScale κ₀ U η δ L (logSize n p) by unfold deprojectScale sumBudget;positivity)
  exact ⟨h.meas,h.nn,h.int,h.est.trans_eq (by unfold deprojectPrice deprojectScale;ring)⟩

/-- On central deterministic comparison levels, both clipped expansions
can be replaced by their affine forms with the same cubic rate. -/
theorem two_pass_affine
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (an:0≤M₆) (dp:0<δ) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass6 P M κ U M₆ →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃V:Rows n p×Vec n→ℝ, Charge ((sample P n).prod (sample ν n)) V (C*(logSize n p^3/n)) ∧
    ∀x w,∀t q:ℝ,0<t → s≤t → |t|≤L*√(logSize n p) →
      0<q → s≤q → |q|≤L*√(logSize n p) →
      populationBase n P A t∈Icc δ (1-δ) → populationBase n P A q∈Icc δ (1-δ) →
      |leftFit ν x t-affineRank n P A t (gramDiff P x)|+
      |leftFit ν (resample x w) q-affineRank n P A q (gramDiff P x+gramNoise id x w)| ≤ V (x,w):=by
  obtain ⟨C,cp₀,h⟩:=two_pass_population wt match3 kp up cp gap ep eu mn an L
  let K:=deprojectPrice κ U η δ L M B
  have kn:0≤K:=by unfold K deprojectPrice deprojectScale sumBudget jointGramCost;positivity
  refine ⟨C+K,by positivity,?_⟩
  intro n p _ _ P A data fac s sn cent
  obtain ⟨V,cv,v⟩:=h n p P A data fac s sn cent
  have d:=cv.add (projection_charge (n:=n) data.1 wt up ep mn dp κ A fac cent L)
  refine ⟨_,⟨d.meas,d.nn,d.int,d.est.trans ?_⟩,?_⟩
  · rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (logSize_ge_one _ _) (by decide)) (Nat.cast_nonneg _)) kn)
  intro x w t q tp st tu qp sq qu mt mq
  have i:=projection_error data.1 kp up ep dp A fac (gramDiff P x) tu sn st cent mt
  have j:=projection_error data.1 kp up ep dp A fac (gramDiff P x+gramNoise id x w) qu sn sq cent mq
  dsimp only; rw [mul_add]
  refine le_trans ?_ (add_le_add (v x w t q tp st tu qp sq qu) (add_le_add i j))
  rw [add_add_add_comm]
  exact add_le_add (abs_sub_le ..) (abs_sub_le ..)

#print axioms two_pass_affine

end OrdinaryWildThreeHalves.EvenFit.One
