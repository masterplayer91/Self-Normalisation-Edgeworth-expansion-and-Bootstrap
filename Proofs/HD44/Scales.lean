import HD44.Design
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

def mu (n p : ℕ) := √(Dsize n p/(n:ℝ))
def Hcore (n p : ℕ) := √(mu n p)⁻¹
def eps (n p : ℕ) := (n:ℝ) * mu n p ^3
def logInv (n p : ℕ) := -log (eps n p)
def coreBound (n p : ℕ) (M : ℝ) := (4+2*M)*Dsize n p

variable [NeZero n] [NeZero p]
theorem mu_pos : 0 < mu n p := by
  have z : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans_le size_lb) z)
theorem mu_sq : n*mu n p^2 = Dsize n p := by
  have z : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  unfold mu;rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ z.ne']
theorem Hp : 0 < Hcore n p := by
  have q := mu_pos (n:=n) (p:=p)
  unfold Hcore; positivity
theorem core_id : mu n p * Hcore n p^2 = 1 := by
  have q := mu_pos (n:=n) (p:=p)
  unfold Hcore
  simp [Real.sq_sqrt, q.le, q.ne']
theorem eps_pos : 0 < eps n p := by
  have q := mu_pos (n:=n) (p:=p)
  have z : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold eps; positivity
theorem rate_eq : eps n p^4 = goalRate n p := by
  have z : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold eps goalRate
  rw [←mu_sq];field_simp;ring
theorem log_pos (rs : goalRate n p < 1) : 0 < logInv n p := by
  apply neg_pos.mpr
  apply Real.log_neg eps_pos
  by_contra! h
  rw [←rate_eq] at rs
  exact (not_le_of_gt rs) (one_le_pow₀ h)
theorem count_scale :
    n*(exp (logInv n p)*(M/Hcore n p^6)) = M := by
  have z : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have t : eps n p * Hcore n p^6 = n := by
    unfold eps
    rw [mul_assoc,show Hcore n p ^6 = (Hcore n p^2)^3 by ring,
      ←mul_pow,core_id];ring
  rw [logInv,exp_neg,exp_log eps_pos]
  have hp := Hp (n:=n) (p:=p)
  have mp := eps_pos (n:=n) (p:=p)
  field_simp
  nlinarith only [congrArg (fun v => v*M) t]
theorem expD : (n:ℝ)*p ≤ exp (Dsize n p) := by
  have z : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have q : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  rw [Dsize,exp_add,exp_add,exp_log z,exp_log q]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left z.le (one_le_exp zero_le_one)) q.le

theorem absorb_dimension :
    (2*p + 2*(p:ℝ)^2)*exp (-(2*Dsize n p)) ≤ 4*goalRate n p := by
  have z : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have pu : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  have q := one_le_pow₀ (size_lb (n:=n) (p:=p)) (n:=6)
  rw [exp_neg,show 2*Dsize n p = Dsize n p+Dsize n p by ring,exp_add,←sq,
    ←div_eq_mul_inv,goalRate,←mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have l : 2*p + 2*(p:ℝ)^2 ≤ 4*(p:ℝ)^2 := by nlinarith
  have a := pow_le_pow_left₀ (by positivity) (expD (n:=n) (p:=p)) 2
  refine (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans ?_
  nlinarith only [a,mul_le_mul_of_nonneg_right q (sq_nonneg (exp (Dsize n p)))]

theorem regular_exception (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p < 1) :
    (sample P n).real {x | ¬ regular P (Hcore n p) (mu n p) (logInv n p) (coreBound n p M) x}
      ≤ 4*goalRate n p := by
  refine le_trans (design mom mu_pos Hp core_id (log_pos rs) (2*Dsize n p) ?_ ?_) absorb_dimension
  · rw [count_scale,coreBound]
    nlinarith [size_lb (n:=n) (p:=p)]
  · rw [coreBound,←mul_assoc, mul_left_comm (n:ℝ),mu_sq]
    linarith

end HD44.Six
