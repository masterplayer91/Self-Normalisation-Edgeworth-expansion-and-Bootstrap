import SelfNormalized.Section821Pair
import SelfNormalized.Section819FixedLocal
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.Experiments (maximum_le_iff)
variable {r l:ℝ}

theorem sum_cap [NeZero p] (data:dataClass P M κ U)
    (fac:∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (zn:0≤z) (tc:curve F s∈Icc η (1-η)):
    (∑J:Finset (Fin p),EvenFit.weight F s z J)≤sumBudget U η z:=by
  refine le_trans (sum_le_sum ?_) (weight_bound data fac up ep zn tc)
  intro J _
  exact le_mul_of_one_le_right (weight_nn zn F s J)
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem last_weight [NeZero p] (data:dataClass P M κ U)
    (fac:∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (tc:curve F s∈Icc η (1-η))
    (rp:0<r) (ru:r≤1):
    level (gaussMask F univ s) (truncOrder r) ≤ sumBudget U η (exp 1)*r^2:=by
  let m:=truncOrder r
  have sp:=radius_nonneg F ep tc
  have bill:=sum_cap data fac up ep (exp_pos 1).le tc
  have e:exp (-(m:ℝ))≤r^2:=(order_drop rp ru).2
  unfold level
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bill (sq_nonneg r))
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ((univ:Finset (Fin p)).powersetCard m))
    (fun J _ _=>mul_nonneg (weight_nn (exp_pos _).le _ _ _) (sq_nonneg _)))
  apply sum_le_sum
  intro J jm
  rw [mask_gauss _ _ sp,if_pos (subset_univ J)]
  have j:J.card=m:=(mem_powersetCard.mp jm).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (weight_nn (exp_pos _).le _ _ _))
  unfold EvenFit.weight avg
  rw [div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro o _
  rw [mul_one,mul_pow,j,←exp_nat_mul,exp_neg,mul_one]
  have ne:(exp (m:ℝ))≠0:=(exp_pos _).ne'
  apply le_of_eq
  field_simp
  ring

end OrdinaryWildThreeHalves.EvenFit.Moving
