import HD44.Tilt
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 1800000

/- Sixth-order adaptation of Section834Capped. -/
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

variable {P : ProbabilityMeasure α} {Y : α → ℝ} {r : ℝ}

def paid (K r : ℝ) (Y : α → ℝ) (x : Fin m → α) :=
  exp (K*∑ i, min 1 (r*(Y (x i))^6))-1

theorem exp_surplus {u : ℝ} : exp u-1 ≤ u*exp u := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_nonneg u)
  rw [←exp_add,neg_add_cancel,exp_zero] at h
  linarith

theorem iid_mgf (P : ProbabilityMeasure α) (f : α → ℝ) (m : ℕ) :
    (∫ x, exp (∑ i, f (x i)) ∂sample P m) =
    (∫ x, exp (f x) ∂(P:Measure α))^m := by
  letI : MeasureSpace α := ⟨(P:Measure α)⟩
  haveI : IsProbabilityMeasure (volume : Measure α) := inferInstanceAs (IsProbabilityMeasure (P:Measure α))
  simp_rw [Real.exp_sum]
  have e := integral_fintype_prod_eq_pow (Fin m) (fun x : α => exp (f x))
  rw [Fintype.card_fin] at e
  exact e

theorem cap_point (kn : 0 ≤ K) (rn : 0 ≤ r) (x : ℝ) :
    exp (K*min 1 (r*x^6)) ≤ 1+(K*exp K*r)*x^6 := by
  let u := K*min 1 (r*x^6)
  have a : u ≤ K := mul_le_of_le_one_right kn (min_le_left ..)
  have b : u ≤ K*(r*x^6) := mul_le_mul_of_nonneg_left (min_le_right ..) kn
  have c := exp_surplus (u:=u)
  have d := mul_le_mul b (exp_le_exp.mpr a) (exp_nonneg _) (by positivity)
  change exp u ≤ _
  linarith only [c,d]

theorem paid_bound (kn : 0 ≤ K) (rn : 0 ≤ r) (mn : 0 ≤ M)
    (ym : Measurable Y) (yi : Integrable (fun x => Y x^6) (P:Measure α))
    (yb : (∫ x, Y x^6 ∂(P:Measure α)) ≤ M) :
    Integrable (paid (m:=m) K r Y) (sample P m) ∧
    (∫ x, paid K r Y x ∂sample P m) ≤ exp (m*(K*exp K*r*M))-1 := by
  let f := fun x => K*min 1 (r*(Y x)^6)
  have fm : Measurable f :=
    measurable_const.mul (measurable_const.min (measurable_const.mul (ym.pow_const 6)))
  have ub (x) : f x ≤ K := mul_le_of_le_one_right kn (min_le_left ..)
  have j : Integrable (fun x => exp (f x)) (P:Measure α) :=
    int_bdd _ fm.exp (V:=exp K) (fun x => by rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (ub x))
  have h : (∫ x, exp (f x) ∂(P:Measure α)) ≤ exp (K*exp K*r*M) := by
    have i := yi.const_mul (K*exp K*r)
    refine (integral_mono j ((integrable_const (1:ℝ)).add i)
      (fun x => cap_point kn rn (Y x))).trans ?_
    simp only [Pi.add_apply,integral_add (integrable_const _) i,integral_const,
      measureReal_univ_eq_one,one_smul,integral_const_mul]
    refine le_trans ?_ (add_one_le_exp _)
    rw [add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left yb (by positivity)) le_rfl
  have z : Measurable (fun x : Fin m → α => ∑ i, f (x i)) :=
    Finset.measurable_sum _ (fun i _ => fm.comp (measurable_pi_apply i))
  have t : Integrable (fun x => exp (∑ i, f (x i))) (sample P m) := by
    apply int_bdd _ z.exp (V:=exp (m*K))
    intro x
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((sum_le_sum fun i _ => ub (x i)).trans_eq (by simp))
  have e : paid (m:=m) K r Y = fun x => exp (∑ i, f (x i)) - 1 := by
    funext x; simp only [paid,f,mul_sum]
  rw [e]
  refine ⟨t.sub (integrable_const _),?_⟩
  rw [integral_sub t (integrable_const _),integral_const,measureReal_univ_eq_one,
      one_smul,iid_mgf,exp_nat_mul]
  exact sub_le_sub (pow_le_pow_left₀ (integral_nonneg fun x => exp_nonneg _) h m) le_rfl


end HD44
