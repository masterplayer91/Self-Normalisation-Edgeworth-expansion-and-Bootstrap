import HD44.Chernoff
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

variable {H : ℝ}

theorem core_meas (H : ℝ) : Measurable (core H) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
    measurable_const measurable_id

theorem second_six (x : ℝ) : x^2 ≤ 1+x^6 := by
  nlinarith only [sq_nonneg (x^2-1),scale_four x,show 0 ≤ x^6 by positivity]
theorem pair_int (mom : Sixth (P:Measure (Vec p)) M) (j k : Fin p) :
    Integrable (fun y => y j*y k) (P:Measure (Vec p)) := by
  refine (((integrable_const (2:ℝ)).add (mom.int6 j)).add (mom.int6 k)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y => ?_)
  change ‖y j*y k‖ ≤ 2 + y j ^6 + y k ^6
  rw [Real.norm_eq_abs,abs_mul]
  nlinarith [sq_nonneg (|y j|-|y k|),sq_abs (y j),sq_abs (y k),second_six (y j),
    second_six (y k),sq_nonneg (y j),sq_nonneg (y k)]

def pair (H s : ℝ) (j k : Fin p) (y : Vec p) :=
  s*(core H (y j)*core H (y k))
theorem pair_meas (j k : Fin p) : Measurable (pair H s j k) := by
  unfold pair
  exact measurable_const.mul (((core_meas H).comp (measurable_pi_apply j)).mul
      ((core_meas H).comp (measurable_pi_apply k)))

theorem pair_cap (vp : 0 < v) (vh : v*H^2=1) (sv : |s| = v)
    (j k : Fin p) (y : Vec p) : pair H s j k y ≤ 1 := by
  apply (le_abs_self _).trans
  unfold pair; rw [abs_mul,sv];exact prod_scale vp vh _ _

theorem pair_mgf (mom : Sixth (P:Measure (Vec p)) M) (vp : 0 < v) (vh : v*H^2=1)
    (hp : 0 < H) (sv : |s| = v) (j k : Fin p) :
    (∫ y, exp (pair H s j k y) ∂(P:Measure (Vec p))) ≤
      exp (s * correl P j k + v^2*(2+M+M)) := by
  have i := (pair_int mom j k).const_mul s
  have rj : Integrable (fun y => 2+y j^6) (P:Measure (Vec p)) :=
    (integrable_const (2:ℝ)).add (mom.int6 j)
  have r : Integrable (fun y => 2+y j^6+y k^6) (P:Measure (Vec p)) := rj.add (mom.int6 k)
  have s1 : Integrable (fun y => 1+s*(y j*y k)) (P:Measure (Vec p)) :=
    (integrable_const (1:ℝ)).add i
  have ie : Integrable (fun y => exp (pair H s j k y)) (P:Measure (Vec p)) :=
    int_bdd _ (pair_meas j k).exp (V:=exp 1) (fun y => by
      rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (pair_cap vp vh sv _ _ _))
  have z := integral_mono ie (s1.add (r.const_mul (v^2)))
    (fun y => pair_exp vp vh hp sv (y j) (y k))
  refine z.trans ?_
  simp only [Pi.add_apply,integral_add (integrable_const _) i,
    integral_add s1 (r.const_mul (v^2)),
    integral_const_mul,integral_add rj (mom.int6 k),
    integral_add (integrable_const _) (mom.int6 j),integral_const,measureReal_univ_eq_one,one_smul]
  apply le_trans _ (add_one_le_exp _)
  unfold correl
  linarith only [mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl (2:ℝ)) (mom.mom6 j)) (mom.mom6 k)) (sq_nonneg v)]

theorem four_small (vp : 0 < v) (vh : v*H^2=1) (x : ℝ) :
    v^2 * core H x ^4 ≤ 1 := by
  have q := pow_le_pow_left₀ (by positivity) (prod_scale vp vh x x) 2
  rw [mul_pow,sq_abs,one_pow] at q
  convert q using 1;ring

theorem four_mgf (mom : Sixth (P:Measure (Vec p)) M) (vp : 0 < v)
    (vh : v*H^2=1) (j : Fin p) :
    (∫ y,exp (v^2*core H (y j)^4) ∂(P:Measure (Vec p))) ≤
        exp (2*v^2*(1+M)) := by
  have im : Measurable (fun y : Vec p => v^2*core H (y j)^4) :=
    measurable_const.mul (((core_meas H).comp (measurable_pi_apply j)).pow_const _)
  have i : Integrable (fun y => exp (v^2*core H (y j)^4)) (P:Measure (Vec p)) :=
    int_bdd _ im.exp (V:=exp 1) (fun y => by
      rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (four_small vp vh _))
  have b (y : Vec p) : exp (v^2*core H (y j)^4) ≤ 1+2*v^2*(1+y j^6) := by
    have q := four_small vp vh (y j)
    have z : 0 ≤ v^2*core H (y j)^4 := by positivity
    have w := exp_small ((abs_of_nonneg z).le.trans q)
    have f : core H (y j)^4 ≤ 1+y j^6 := by
      unfold core;split
      · simp;positivity
      exact scale_four _
    nlinarith only [w,mul_le_mul_of_nonneg_left f (sq_nonneg v),mul_le_mul_of_nonneg_left q z]
  have r : Integrable (fun y => 2*v^2*(1+y j^6)) (P:Measure (Vec p)) :=
    ((integrable_const (1:ℝ)).add (mom.int6 j)).const_mul (2*v^2)
  refine (integral_mono i ((integrable_const (1:ℝ)).add r) b).trans ?_
  simp only [Pi.add_apply,integral_add (integrable_const _) r,integral_const_mul,
    integral_add (integrable_const _) (mom.int6 j),integral_const,measureReal_univ_eq_one,one_smul]
  apply le_trans _ (add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left (mom.mom6 j) (sq_nonneg v)]

end HD44.Six
