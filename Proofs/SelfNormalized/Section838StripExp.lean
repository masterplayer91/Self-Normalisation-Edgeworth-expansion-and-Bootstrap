import SelfNormalized.Section838StripDiscount
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 900000

def fee (M L r t : ℝ) := exp (t + M*(L/r^3)+(4+exp 1)*exp (L*r)*L^3*(1+M))

/-- The change-of-measure price retains the full Gaussian exponential.
The extra factor is independent of n and p. -/
theorem strong_discount [NeZero n] [NeZero p] (mn : 0 ≤ M)
    (ln : 0 ≤ L) (rp : 0 < r) (sn : 0 ≤ s)
    (ss : s ≤ L*√(logSize n p)) (rs : logSize n p ^3/n ≤ 1) (t : ℝ) :
    discountCost n p M r s (s^2-t) ≤ fee M L r t * exp (-(s^2)/2) := by
  let D := logSize n p
  let m := √(n:ℝ)
  let h := r*m/√D
  let a := s/m
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have dp : 1 ≤ D := logSize_ge_one n p
  have dd : 0 < D := zero_lt_one.trans_le dp
  have mp : 0 < m := sqrt_pos.mpr np
  have ms : m^2 = (n:ℝ) := sq_sqrt np.le
  have ds := sqrt_pos.mpr dd
  have db : D^3 ≤ n := (div_le_one np).mp rs
  have cube : (√D)^3 ≤ m := by
    refine le_of_sq_le_sq ?_ mp.le
    rw [←pow_mul,mul_comm (3:ℕ),pow_mul,sq_sqrt dd.le,ms]
    exact db
  have dc : D^2 ≤ m^2 := (pow_le_pow_right₀ dp (by decide : 2 ≤ 3)).trans (db.trans_eq ms.symm)
  have lever : a*h ≤ L*r := by
    calc a*h = s/√D*r := by unfold h a;field_simp [mp.ne',ds.ne'] <;> ring
         _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ ds).mpr ss) rp.le
  have bias : s*m/h^3 ≤ L/r^3 := by
    have hp : 0 < h := by unfold h; positivity
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ss mp.le)
       (pow_nonneg hp.le 3)).trans ?_
    calc
      _ = (L/r^3)*(D^2/m^2) := by
        change L*√D*m/h^3 = _
        unfold h
        rw [←show (√D)^4=D^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt dd.le]]
        field_simp [ds.ne',mp.ne',rp.ne']
        <;> ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr dc)
  have c3 : s^3/m ≤ L^3 := by
    refine (div_le_iff₀ mp).mpr ?_
    refine (pow_le_pow_left₀ sn ss 3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left cube (by positivity)
  have e1 := mul_le_mul_of_nonneg_left bias mn
  have e2 := mul_le_mul (exp_le_exp.mpr lever) c3 (by positivity) (exp_nonneg _)
  have e3 := mul_le_mul_of_nonneg_left e2
     (by positivity : 0 ≤ (4+exp 1)*(1+M))
  have hp : 0 < h := by unfold h; positivity
  have alg : (n:ℝ)*(a*(M/h^3)+a^2/2+(4+exp 1)*exp (a*h)*a^3*(1+M)) =
      M*(s*m/h^3)+s^2/2+(4+exp 1)*(1+M)*(exp (a*h)*(s^3/m)) := by
    rw [←ms]
    unfold a
    field_simp [mp.ne',hp.ne']
    <;> ring
  unfold fee
  rw [←exp_add]
  apply exp_le_exp.mpr
  change (n:ℝ)*(a*(M/h^3)+a^2/2+(4+exp 1)*exp (a*h)*a^3*(1+M))-(s^2-t) ≤ _
  rw [alg]
  linarith only [e1,e3]

#print axioms strong_discount
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
