import HD44.WMoveLane
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
open Osc.Cubic.Observed
open TrialPoly (pulse)
variable [NeZero n] [NeZero p]
variable {D : Rows p p} {x₀ : Slot p → ℝ} {j : Fin p} {a t s H J b r : ℝ}
  {W : Weights p C} {L : Fin k → Fin p → Params p} {diag : Bool}

theorem pulse_controlled {c : Tuple p k → ℝ} {τ : Tuple p k → Term p}
    (charge : ∀ t j,allocate (τ t) j ≤ ∑ i, if t i = j then (1:ℝ) else 0)
    (test : ∀ j : Fin p, ∀ s : ℝ, 0 ≤ s → s * influence W I j ≤ 1 →
      (∑ t,price (pulse j s) t * |c t|) ≤ H) : ControlledTensor W I H c τ := by
  have mass : ∑ t,|c t| ≤ H := by
    simpa [price,pulse] using test 0 0 le_rfl (by simp)
  refine ⟨mass,fun j => dual_scalar ?_ ((sum_nonneg fun _ _ => abs_nonneg _).trans mass) ?_⟩
  · exact add_nonneg (W.nn _) (by split <;> norm_num)
  intro r hr hu
  refine le_trans ?_ (test j r hr hu)
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [mul_left_comm,mul_comm (|c t|)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (charge t j) hr).trans ?_
  unfold price
  apply le_add_of_nonneg_of_le zero_le_one
  simp only [pulse,mul_sum,mul_ite,mul_one,mul_zero,le_refl]

theorem move_four_eq (Y : Rows n p) (q a r : ℝ) (I : Finset (Fin p)) (u : Tuple p 4) :
    fit4 Y q a r I u =
      (r/24) * moveTerm Y q a I false (lane4 p) u -
      (1/8) * moveTerm Y q a I true (lane22 p) u := by
  simp [fit4,moveTerm,coef4,coef22,lane4,lane22,List.ofFn_succ]
  ring

theorem move_six_eq (Y : Rows n p) (q a : ℝ) (I : Finset (Fin p)) (u : Tuple p 6) :
    fit6 Y q a I u = (1/288) * moveTerm Y q a I false (lane6 p) u := by
  simp [fit6,moveTerm,coef33,lane6,List.ofFn_succ]
  ring

theorem moveFourth_one : 1 ≤ moveFourth := by
  unfold moveFourth
  linarith [abs_nonneg (Wild45.raw Wild45.W₁ 4),abs_nonneg (Wild45.raw Wild45.W₂ 4)]

theorem moveFourth_bound {ν : ProbabilityMeasure ℝ} (hv : ν = Wild45.W₁ ∨ ν = Wild45.W₂) :
    |Wild45.raw ν 4 / 24| + |(1:ℝ)/8| ≤ moveFourth := by
  unfold moveFourth
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<24),abs_of_pos (by norm_num : (0:ℝ)<1/8)]
  rcases hv with rfl|rfl <;>
    linarith [abs_nonneg (Wild45.raw Wild45.W₁ 4),abs_nonneg (Wild45.raw Wild45.W₂ 4)]

theorem move_sum_sub {v w : ι → ℝ} {a b : ℝ} (f : ι → ℝ) (fn : ∀ i,0 ≤ f i)
    (h₁ : (∑ i,f i * |v i|) ≤ H) (h₂ : (∑ i,f i * |w i|) ≤ H) :
    (∑ i,f i * |a * v i - b * w i|) ≤ (|a|+|b|)*H := by
  rw [add_mul]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (fn i)).trans_eq ?_
  rw [abs_mul,abs_mul]
  ring

variable {ν : ProbabilityMeasure ℝ}

namespace MoveData
variable (m : MoveData P F W Y D x₀ q η M K T κ β ρ A)
include m

theorem move_tensors (pa : padded η a) (pt : padded η t) (ne : I.Nonempty)
    (hi : I.card ≤ order n p) (hv : ν = Wild45.W₁ ∨ ν = Wild45.W₂) :
    let H := cover (table F q) (moveCoefficient η M K T κ) I * |t-a|
    ControlledTensor W I H (fun z => fit4 Y q t (Wild45.raw ν 4) I z -
      fit4 Y q a (Wild45.raw ν 4) I z) single4 ∧
    ControlledTensor W I H (fun z => fit6 Y q t I z - fit6 Y q a I z) paired6 := by
  let H₀ := cover (table F q) (moveCore η M K T κ) I * |t-a|
  have bn := zero_le_one.trans (moveBase_one m.kp (zero_lt_one.trans_le m.loc.Ap) η M K)
  have cn : 0 ≤ moveCore η M K T κ :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) bn
  have hn : 0 ≤ H₀ := mul_nonneg (cover_nn (table_nn F q) cn I) (abs_nonneg _)
  have high : moveFourth * H₀ ≤ cover (table F q) (moveCoefficient η M K T κ) I * |t-a| := by
    unfold H₀
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (cover_scale cn ne moveFourth_one (le_max_right _ _)) (abs_nonneg _)
  constructor
  · refine pulse_controlled dual_single ?_
    intro j s sn si
    have h₄ := m.move_lane pa pt ne hi (by decide : 4 ≤ 6) (single_lane4 p) (size_lane4 p)
      false sn si
    have h₂₂ := m.move_lane pa pt ne hi (by decide : 4 ≤ 6) (single_lane22 p) (size_lane22 p)
      true sn si
    have b := move_sum_sub (a:=Wild45.raw ν 4 /24) (b:=(1:ℝ)/8)
      _ (pulse_price_nn j sn) h₄ h₂₂
    refine le_trans ?_ (b.trans ((mul_le_mul_of_nonneg_right (moveFourth_bound hv) hn).trans high))
    apply sum_le_sum
    intro u _
    rw [move_four_eq,move_four_eq,sub_sub_sub_comm,←mul_sub,←mul_sub]
  · refine pulse_controlled dual_paired ?_
    intro j s sn si
    have h₆ := m.move_lane pa pt ne hi (by decide : 6 ≤ 6) (single_lane6 p) (size_lane6 p)
      false sn si
    refine le_trans ?_ (h₆.trans ((le_mul_of_one_le_left hn moveFourth_one).trans high))
    apply sum_le_sum
    intro u _
    rw [move_six_eq,move_six_eq,←mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (pulse_price_nn j sn u)
    exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num [abs_of_pos])
end MoveData

end HD44.Six.Counts.SparseRank.Tilt.Jet
