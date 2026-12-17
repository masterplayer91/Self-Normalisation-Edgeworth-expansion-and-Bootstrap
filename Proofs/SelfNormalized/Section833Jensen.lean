import SelfNormalized.Section833Fitted
import SelfNormalized.Section833Linear
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


omit [MeasurableSpace α] in
theorem jensen [NeZero n] (x : Fin n → α) (v : α → ℝ) :
    empirical v x ^ 4 ≤ empirical (fun y => v y ^ 4) x := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let w := fun _ : Fin n => (n:ℝ)⁻¹
  have h : mass w ≤ 1 := by
    simp [mass,w,abs_of_nonneg (inv_nonneg.mpr np.le),mul_inv_cancel₀ np.ne']
  have a := linear_fourth w (fun i => v (x i)) h
  unfold applySum fourthMass at a
  simpa only [empirical,w,←mul_sum,←sum_div,abs_of_nonneg (inv_nonneg.mpr np.le),inv_mul_eq_div] using a

structure MeanMap (F : Forms ι α) (L : α → ℝ) (m : (Fin n → α) → α) : Prop where
  fx : ∀ i x, F.x i (m x) = empirical (F.x i) x
  fy : ∀ i x, F.y i (m x) = empirical (F.y i) x
  fz : ∀ i x, F.z i (m x) = empirical (F.z i) x
  fl : ∀ x, L (m x) = empirical L x

namespace Forms
variable (F : Forms ι α) {L : α → ℝ} {m : (Fin n → α) → α}

def meanWidth (F : Forms ι α) (L : α → ℝ) (τ d : ℝ)
    (m : (Fin n → α) → α) (x : Fin n → α) :=
  F.meanCost (m x) + L (m x)^2 +
    2*(17+9*|τ|)*d^2*empirical (expandedU F.envelope L) x

omit [MeasurableSpace α] in
theorem jensenU [NeZero n] (map : MeanMap F L m) (x : Fin n → α) :
    expandedU F.envelope L (m x) ≤ empirical (expandedU F.envelope L) x := by
  have h (i) :
      (F.x i (m x))^4 + (F.y i (m x))^4 + (F.z i (m x))^4 ≤
      (∑ j, ((F.x i (x j))^4 + (F.y i (x j))^4 + (F.z i (x j))^4))/(n:ℝ) := by
    rw [map.fx,map.fy,map.fz,sum_add_distrib,sum_add_distrib,add_div,add_div]
    exact add_le_add (add_le_add (jensen x _) (jensen x _)) (jensen x _)
  unfold expandedU empirical
  rw [sum_add_distrib,add_div,map.fl]
  refine add_le_add ?_ (jensen x _)
  unfold envelope
  rw [sum_comm (s:=univ (α:=Fin n)),sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

omit [MeasurableSpace α] in
theorem reduce_width [NeZero n] (map : MeanMap F L m) (τ d : ℝ) (x : Fin n → α) :
    empirical (F.width L τ d (m x)) x ≤ F.meanWidth L τ d m x := by
  let a := 17+9*|τ|
  have an : 0 ≤ a := by unfold a;positivity
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let J := F.meanCost (m x)+L (m x)^2
  let U := expandedU F.envelope L
  have e : empirical (F.width L τ d (m x)) x = J+a*d^2*(empirical U x+U (m x)) := by
    change (∑ i, (J+a*d^2*(U (x i)+U (m x))))/(n:ℝ) = _
    rw [sum_add_distrib,←mul_sum,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul]
    unfold empirical J
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    <;> ring
  rw [e]
  refine add_le_add le_rfl ?_
  have b : U (m x) ≤ empirical U x := F.jensenU map x
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl b)
    (show 0 ≤ a*d^2 by positivity)).trans_eq (by unfold a U;ring)

#print axioms reduce_width
end Forms

end OrdinaryWildThreeHalves.Calibration
