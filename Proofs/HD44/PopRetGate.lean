import HD44.PopRetLift
import HD44.OrderCost
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

def fuel (n : ℕ) (F : Fin p → Cubic p) (j : Fin p) (x : Vec p) :=
  x j^2 + (∑ i, |(F j).w i| * |(F j).row n i x|^3) / (mu n p^2)^3

def retained (n : ℕ) (F : Fin p → Cubic p) (I : Finset (Fin p)) (J : ℝ) :=
  {x : Vec p | (∑ j ∈ I,fuel n F j x) ≤ J*I.card}

theorem fuel_nn (n : ℕ) (F : Fin p → Cubic p) (j : Fin p) (x : Vec p) :
    0 ≤ fuel n F j x := by unfold fuel; positivity

theorem retained_meas (n : ℕ) [NeZero n] (F : Fin p → Cubic p) (I : Finset (Fin p)) (J : ℝ) :
    MeasurableSet (retained n F I J) := by
  refine measurableSet_le (Finset.measurable_sum _ ?_) measurable_const
  intro j _
  exact ((measurable_pi_apply j).pow_const 2).add ((Finset.measurable_sum _
    (fun i _ => measurable_const.mul (((F j).row_m n i).abs.pow_const 3))).div_const _)

theorem retained_gate {x : Vec p} (h : x ∈ retained n F I J) {j : Fin p} (hj : j ∈ I) :
    x ∈ (F j).gate n (J*I.card) := by
  have hp := mu_pos (n:=n) (p:=p)
  have v := (single_le_sum (f:=fun l => fuel n F l x) (fun _ _ => fuel_nn ..) hj).trans h
  apply (div_le_iff₀ (by positivity : 0 < (mu n p^2)^3)).mp
  exact (le_add_of_nonneg_left (sq_nonneg (x j))).trans v

theorem fuel_bound (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)
    {j : Fin p} (scale : (F j).Scale n P j B) :
    Integrable (fuel n F j) (P:Measure (Vec p)) ∧
    (∫ x,fuel n F j x ∂(P:Measure (Vec p))) ≤ 1+B^2 := by
  let Q := (P:Measure (Vec p))
  let f := fun i x => |(F j).w i| * |(F j).row n i x|^3
  have hi (i) (_ : i ∈ univ) : Integrable (f i) Q :=
    ((Cubic.bounded3 scale i).int Q).const_mul _
  have ia := (integrable_finset_sum _ hi).div_const ((mu n p^2)^3)
  have ij : Integrable (fun x => x j^2) Q := by simpa [sq] using pair_int mom j j
  refine ⟨ij.add ia,?_⟩
  change (∫ x,x j^2+(∑ i,f i x)/(mu n p^2)^3 ∂Q) ≤ _
  rw [integral_add ij ia,integral_div,integral_finset_sum _ hi]
  have h : (∫ x,x j^2 ∂Q) = 1 := by simpa [sq,correl,Q] using (std j).2
  rw [h]
  have mp := mu_pos (n:=n) (p:=p)
  have bn := zero_lt_one.trans_le scale.one
  refine add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr ?_)
  have a := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (scale.moment i) (abs_nonneg ((F j).w i))
  have b := mul_le_mul_of_nonneg_right scale.ad.1 (show 0 ≤ B*(mu n p^2)^3 by positivity)
  unfold f Q
  simp only [integral_const_mul]
  rw [←sum_mul] at a
  exact a.trans (b.trans_eq (by ring))

theorem rare_gate (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)
    (scale : ∀ j,(F j).Scale n P j B) (ine : I.Nonempty) (jp : 0 < J) :
    (P:Measure (Vec p)).real (retained n F I J)ᶜ ≤ (1+B^2)/J := by
  have kp : 0 < (I.card:ℝ) := by exact_mod_cast ine.card_pos
  have ic (j) (_ : j ∈ I) := (fuel_bound std mom (scale j)).1
  have k := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (show ∀ x,0 ≤ ∑ j ∈ I,fuel n F j x from fun x => sum_nonneg fun j _ => fuel_nn ..))
    (integrable_finset_sum _ ic) (J*I.card)
  have m := sum_le_sum (s:=I) fun j _ => (fuel_bound std mom (scale j)).2
  rw [sum_const,nsmul_eq_mul] at m
  rw [integral_finset_sum _ ic] at k
  apply le_of_mul_le_mul_left _ (show 0 < J*I.card by positivity)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)).trans
    (k.trans (m.trans_eq ?_))
  · intro x hx
    change ¬ (∑ j ∈ I,fuel n F j x) ≤ J*I.card at hx
    exact (lt_of_not_ge hx).le
  field_simp
  ring

end Osc.Retain
end HD44.Six
