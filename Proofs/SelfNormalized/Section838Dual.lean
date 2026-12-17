import SelfNormalized.Section837Coverage
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}

theorem fit_dual (A : Fin k → Vec p) (R H : Matrix (Fin k) (Fin k) ℝ)
    (fac : ∀ j l, (∑ i,A j i*A l i) = R j l) (inv : H*R = 1) :
    ∀ j l, (∑ i,(∑ m,H j m*A m i)*A l i) = if j = l then 1 else 0 := by
  intro j l
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [←mul_sum,fac,←Matrix.mul_apply,inv,Matrix.one_apply]


theorem fit_dual_energy {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (kp : 0 < κ) (up : 0 < U) (A : Fin k → Vec p) (J : Fin k ↪ Fin p)
    (fac : ∀ j l,(∑ i,A j i*A l i) = pop J P j l) (j : Fin k) :
    OrdinaryWildThreeHalves.energy (fitDual P J A j) ≤ 1/κ := by
  let R := blockPopulation P J
  let F := R⁻¹
  let D := fitDual P J A
  have unit : IsUnit R.det := isUnit_iff_ne_zero.mpr (block_positive P data kp J).det_pos.ne'
  have dual : ∀ j l, (∑ i,D j i*A l i) = if j = l then 1 else 0 :=
    fit_dual A R F fac (Matrix.nonsing_inv_mul R unit)
  have e : OrdinaryWildThreeHalves.energy (D j) = F j j := by
    change (∑ i, (D j i)^2) = _
    have ee (i) : D j i ^ 2 = ∑ l, F j l * (D j i * A l i) := by
      rw [sq]
      conv_lhs => rhs; change ∑ l, F j l * A l i
      rw [mul_sum]
      apply sum_congr rfl
      intro l _; ring
    simp_rw [ee]
    rw [sum_comm]
    simp [←mul_sum,dual,mul_ite]
  rw [e]

  exact (le_abs_self (F j j)).trans (inv_mag data kp J j j)

theorem e_non (v:Vec p) : 0 ≤ OrdinaryWildThreeHalves.energy v := sum_nonneg fun _ _=>sq_nonneg _
theorem sum_sq (v:Vec k) : (∑ i,v i)^2 ≤ (k:ℝ) * ∑ i,v i^2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1:ℝ)) v)

theorem direction_energy {D : Fin k → Vec p} (du : ∀ j,OrdinaryWildThreeHalves.energy (D j) ≤ 1/κ)
    (kp : 0 < κ) (u : Vec k) {r Q : ℝ} (hu : ∀ j, |u j| ≤ r)
    (rn : 0 ≤ r) (bound : k*r ≤ Q) :
    OrdinaryWildThreeHalves.energy (fitDirection D u) ≤ Q^2*(1/κ) := by
  unfold OrdinaryWildThreeHalves.energy fitDirection
  refine (sum_le_sum (fun i _ => sum_sq (fun j => u j*D j i))).trans ?_
  simp only [mul_pow,←mul_sum]
  rw [sum_comm]
  have h (j) : u j ^ 2 * (∑ i, D j i ^ 2) ≤ r^2*(1/κ) :=
    mul_le_mul (sq_le_sq.mpr ((hu j).trans (le_abs_self _))) (du j)
      (e_non (D j)) (sq_nonneg r)
  simp only [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun j _ => h j)
    (Nat.cast_nonneg k)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = ((k:ℝ)*r)^2*(1/κ) := by ring
    _ ≤ _ := by gcongr

#print axioms fit_dual_energy
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
