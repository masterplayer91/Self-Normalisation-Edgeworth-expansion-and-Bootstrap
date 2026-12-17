import MixR28Cancel
import MixR28Error
/-! Signed replacement contracts the derivative budget by h³ per row.
No symmetry or higher moments of row coordinates are needed here. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}

theorem one_integral (np : 0 < n) (reg : Reg (k+3) C F) (u : State p)
    (P : RowLaw p) (std : standardRows P) (mom : momentBound P 3 M)
    (w : Vec p → Vec p) (S : Vec p → State p) (ms : Measurable S)
    (small : ∀ x, stepSize n * size x ≤ 1 →
      S x = stepSize n • horiz x + (stepSize n)^2 • vert (w x))
    (bd : ∀ x, ‖vert (w x)‖ ≤ size x ^ 2)
    (wi : ∀ i, Integrable (fun x => w x i) (P : Measure (Vec p)))
    (we : ∀ i, (∫ x, w x i ∂(P : Measure (Vec p))) = 1) :
    |(∫ x, F (u+S x) ∂(P : Measure (Vec p))) - expected F u (stepSize n) (correl P)| ≤
      (5*C)*stepSize n^3*(1+p*M) := by
  let μ := (P : Measure (Vec p))
  let f := fun x : Vec p => F (u+S x)
  let g := fun x => poly F u (stepSize n) (horiz x) (vert (w x))
  let a := (5*C)*stepSize n^3
  let W := fun x : Vec p => 1 + ∑ i, |x i|^(3:ℝ)
  have hp := hstep_pos np
  have cp := reg.nonneg
  have an : 0 ≤ a := by unfold a; positivity
  have fi : Integrable f μ := shift_integrable P reg ms u
  obtain ⟨gi,ge⟩ := poly_mean reg P std mom u (stepSize n) w wi we
  have gd : Integrable W μ :=
    (integrable_const _).add (integrable_finset_sum _ fun i _ => (mom i).1)
  have mg : (∫ x, W x ∂μ) ≤ 1+p*M := by
    dsimp [W]
    rw [integral_add (integrable_const _) (integrable_finset_sum _ fun j _ => (mom j).1),
      integral_const, integral_finset_sum _ (fun j _ => (mom j).1)]
    simp only [measureReal_univ_eq_one, smul_eq_mul, one_mul]
    exact add_le_add_left ((sum_le_sum (fun j _ => (mom j).2)).trans_eq (by simp)) _
  have e (x : Vec p) : |f x - g x| ≤ a * W x := by
    apply (one_error np reg u w S small bd x).trans
    apply mul_le_mul_of_nonneg_left _ an
    have h := size_power x (by norm_num : (0:ℝ) ≤ 3)
    rw [← rpow_natCast (size x) 3]
    norm_num
    exact h
  rw [← ge,← integral_sub fi gi]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono (fi.sub gi).abs (gd.const_mul a) e).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left mg an

def cost (p : ℕ) (M Q : ℝ) := 5*((1+p*M)+(1+p*Q))

theorem delta_bound (np : 0 < n) (reg : Reg (k+3) C F)
    (P R : RowLaw p) (ps : standardRows P) (rs : standardRows R) (eq : correl R = correl P)
    (pm : momentBound P 3 M) (rm : momentBound R 3 Q) (u : State p) :
    |delta P R n F u| ≤ C * (cost p M Q * stepSize n ^ 3) := by
  have wi (i : Fin p) : Integrable (fun x => dataV x i) (P : Measure (Vec p)) := by
    simpa [dataV,pow_two] using pair_int P pm i i
  have we (i : Fin p) : (∫ x, dataV x i ∂(P : Measure (Vec p))) = 1 := by
    simpa [dataV,pow_two,correl] using (ps i).2
  have a := one_integral np reg u P ps pm dataV (dataStep n) (step_data_meas _ _)
    (data_eq np) dataV_bound wi we
  have b := one_integral np reg u R rs rm gaussV (gaussStep n) (step_gauss_meas _ _)
    gauss_eq gaussV_bound (fun _ => integrable_const _) (by intro i; simp [gaussV])
  rw [eq,abs_sub_comm] at b
  exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq (by unfold cost; ring))

theorem delta_reg (k : ℕ) (np : 0 < n) (reg : Reg (k+3) C F)
    (P R : RowLaw p) (ps : standardRows P) (rs : standardRows R) (eq : correl R = correl P)
    (pm : momentBound P 3 M) (rm : momentBound R 3 Q) :
    Reg k (C * (cost p M Q * stepSize n ^ 3)) (delta P R n F) := by
  induction k generalizing C F with
  | zero =>
    exact ⟨(delta_deriv P R n reg).1.continuous.measurable,delta_bound np reg P R ps rs eq pm rm⟩
  | succ k ih =>
    obtain ⟨d,h⟩ := delta_deriv P R n reg
    refine ⟨delta_bound np reg P R ps rs eq pm rm,d,?_⟩
    intro v
    rw [h,mul_right_comm C]
    exact ih (reg.next v)

theorem iter_reg (s k : ℕ) (np : 0 < n) (reg : Reg (k+3*s) C F)
    (P R : RowLaw p) (ps : standardRows P) (rs : standardRows R) (eq : correl R = correl P)
    (pm : momentBound P 3 M) (rm : momentBound R 3 Q) :
    Reg k (C * (cost p M Q * stepSize n ^ 3)^s) ((delta P R n)^[s] F) := by
  induction s generalizing C F with
  | zero => simpa using reg
  | succ s ih =>
    rw [Function.iterate_succ_apply,pow_succ',← mul_assoc]
    rw [show k+3*(s+1) = k+3*s+3 by omega] at reg
    exact ih (delta_reg _ np reg P R ps rs eq pm rm)

theorem iter_bound (s : ℕ) (np : 0 < n) (reg : Reg (3*s) C F)
    (P R : RowLaw p) (ps : standardRows P) (rs : standardRows R) (eq : correl R = correl P)
    (pm : momentBound P 3 M) (rm : momentBound R 3 Q) (x : State p) :
    |(delta P R n)^[s] F x| ≤ (C * cost p M Q ^ s) * stepSize n ^ (3*s) := by
  have h := (iter_reg s 0 np (by simpa using reg : Reg (0+3*s) C F) P R ps rs eq pm rm).bound x
  rwa [mul_pow,← pow_mul,← mul_assoc] at h

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.iter_bound
