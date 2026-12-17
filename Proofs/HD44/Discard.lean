import HD44.Reduction
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 1800000
variable {m n p k l : ℕ} {a b c s t u v x y z D M K L A B C δ η ρ κ : ℝ}

open OrdinaryWildThreeHalves.AdaptiveSieve.Crossing
/-- If a score splits into retained and removed parts, Cauchy's inequality
costs at most the number of removed entries in the squared score. -/
theorem drop_score {u v z d m h : ℝ} (vn : 0 ≤ v) (dn : 0 ≤ d)
    (mn : 0 ≤ m) (hn : 0 ≤ h) (ret : u^2 ≤ h*v) (del : z^2 ≤ m*d) :
    (u+z)^2 ≤ (h+m)*(v+d) := by
  have e : 2*u*z ≤ h*d+m*v := by
    by_contra! l
    have t : (h*d+m*v)^2 < (2*u*z)^2 :=
      pow_lt_pow_left₀ l (by positivity) (by decide)
    have b := mul_le_mul ret del (sq_nonneg _) (mul_nonneg hn vn)
    nlinarith only [t,b,sq_nonneg (h*d-m*v)]
  nlinarith only [e,ret,del]

theorem exp_quadratic {x : ℝ} (xn : 0 ≤ x) :
    exp x - 1 - x ≤ x^2 * exp x := by
  have h := exp_surplus (u:=x)
  have g := mul_le_mul_of_nonneg_left h xn
  nlinarith

/-- Price of all configurations with at least two marks, beyond the
additive charge. Marks in distinct columns need not be independent. -/
theorem higher_marks {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α)
    {f : α → ℝ} (fm : Measurable f) (K : ℝ) (kn : 0 ≤ K)
    (zero_one : ∀ y, f y = 0 ∨ f y = 1)
    (freq : n*(∫ y, f y ∂(P:Measure α)) ≤ a) (ap : 0 ≤ a) (ac : a ≤ 1) :
    let U := fun x : Fin n → α => ∑ i, f (x i)
    (∫ x, (exp (K*U x) - 1 - (exp K - 1)*U x) ∂sample P n)
      ≤ (exp K - 1)^2 * exp (exp K - 1) * a^2 := by
  intro U
  let c := exp K-1
  have cn : 0 ≤ c := sub_nonneg.mpr (one_le_exp_iff.mpr kn)
  have nn : ∀ y, 0 ≤ f y := fun y => by rcases zero_one y with q|q <;> simp [q]
  have up : ∀ y, f y ≤ 1 := fun y => by rcases zero_one y with q|q <;> simp [q]
  have fi := int_bdd P fm (V:=1) (fun y => by rw [abs_of_nonneg (nn y)];exact up y)
  have pr := fun i : Fin n => sample_row_preserving P i
  have ui (i : Fin n) (_ : i ∈ univ) : Integrable (fun x => f (x i)) (sample P n) := ((pr i).integrable_comp fm.aestronglyMeasurable).mpr fi
  have iu : Integrable U (sample P n) := integrable_finset_sum _ ui
  have eu : (∫ x,U x ∂sample P n) = n*(∫ y, f y ∂(P:Measure α)) := by
    unfold U
    rw [integral_finset_sum _ ui]
    have eq (i : Fin n) : (∫ x, f (x i) ∂sample P n) = ∫ y, f y ∂(P:Measure α) := by
      have t := integral_map (μ:=sample P n) (f:=f) (pr i).measurable.aemeasurable
        fm.aestronglyMeasurable
      rw [(pr i).map_eq] at t
      exact t.symm
    simp_rw [eq]
    simp
  let q := ∫ y, f y ∂(P:Measure α)
  have qp : 0 ≤ q := integral_nonneg nn
  have em : (∫ x,exp (K*U x) ∂sample P n) = (1+c*q)^n := by
    unfold U
    simp_rw [mul_sum]
    rw [iid_mgf P (fun y => K*f y) n]
    have h : (fun y => exp (K*f y)) = fun y => 1+c*f y := by
      funext y
      rcases zero_one y with t|t <;> simp [t,c]
    rw [h,integral_add (integrable_const _) (fi.const_mul c),integral_const,
      measureReal_univ_eq_one,one_smul,integral_const_mul]
  have un : ∀ x, U x ≤ n := fun x => (sum_le_sum fun i _ => up (x i)).trans_eq (by simp)
  have um : Measurable U := Finset.measurable_sum _ (fun i _ => fm.comp (measurable_pi_apply i))
  have ie : Integrable (fun x => exp (K*U x)) (sample P n) := by
    refine (integrable_const (exp (K*n))).mono' (measurable_const.mul um).exp.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (un x) kn)
  have ih : Integrable (fun x => exp (K*U x)-1) (sample P n) := ie.sub (integrable_const (1:ℝ))
  rw [integral_sub ih (iu.const_mul (exp K - 1)),
    integral_sub ie (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,
    integral_const_mul,eu,em]
  change (1+c*q)^n-1-c*(n*q) ≤ c^2*exp c*a^2
  have e : (1+c*q)^n ≤ exp (c*(n*q)) := by
    rw [show c*(n*q) = n*(c*q) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm];exact add_one_le_exp _) _
  have t := mul_le_mul_of_nonneg_left freq cn
  refine (sub_le_sub (sub_le_sub e le_rfl) le_rfl).trans ((exp_quadratic (by positivity)).trans ?_)
  have u : c*(n*q) ≤ c := t.trans (mul_le_of_le_one_right cn ac)
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) t 2)
    (exp_le_exp.mpr u) (exp_nonneg _) (sq_nonneg _)).trans_eq (by ring)

end HD44
