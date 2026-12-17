import SelfNormalized.Section839TailFouTarget
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One.Refit
open OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant bil)
open Section811
set_option maxHeartbeats 3700000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)


theorem gaussian_phase (θ y:Vec k) (R:Table k) (diag:∀j,R j j=1) :
    ‖gaussian (contour θ y) t R‖=exp (bil R θ θ/2)*exp (-(bil R y y/2)) := by
  rw [gaussian_eq _ _ _ diag,Complex.norm_exp,←Real.exp_add,←sub_eq_add_neg,←sub_div]
  apply congrArg Real.exp
  rw [Complex.div_ofNat_re]
  congr 1
  simp only [Complex.div_ofNat_re,Complex.re_sum,contour,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_add,add_zero,sub_zero,bil,
    ←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

def phaseCeiling (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p) (θ y:Vec k) (c κ T:ℝ):=
  2*exp 1*exp (bil (pop J P) θ θ/2)*exp (-(fitDecay (exp (-2)*c) κ)*min (energy y) (T^2))

theorem population_phase_le (data:dataClass P M κ U) (kp:0<κ) (cp:0<c) (θ y:Vec k) (T:ℝ):
    ‖gaussian (contour θ y) t (pop J P)‖≤phaseCeiling P J θ y c κ T:=by
  have d:∀j,pop J P j j=1:=fun j=>(gaussian_class_from_data P data).1 (J j) |>.2
  have lower:κ*energy y≤bil (pop J P) y y:=(population_block_spectrum P data J y).1
  have dec:fitDecay (exp (-2)*c) κ ≤ κ/2:=by
    have h:decay (exp (-2)*c) ≤ 1/2:=min_le_left ..
    unfold fitDecay
    linarith only [kp,mul_le_mul_of_nonneg_right h (show 0≤κ/8 by positivity)]
  have w:fitDecay (exp (-2)*c) κ * min (energy y) (T^2) ≤ bil (pop J P) y y/2:=by
    apply (mul_le_mul_of_nonneg_left (min_le_left ..) (fit_decay_pos (by positivity) kp).le).trans
    linarith only [lower,mul_le_mul_of_nonneg_right dec (e_non y)]
  rw [gaussian_phase t θ y _ d]
  have t1:1≤2*exp 1:=one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp zero_le_one)
  exact mul_le_mul (le_mul_of_one_le_left (exp_nonneg _) t1)
    (exp_le_exp.mpr (by rw [neg_mul];exact neg_le_neg w)) (exp_nonneg _) (by positivity)

theorem phase_le [NeZero n] (data:dataClass P M κ U)
    (wt:weightClass ν B) (bn:0≤B) (mm:Matches ν)
    (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {H T:ℝ} (g:Geometry (centeredDesign J x) univ B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (θ:Vec k)
    (th:energy θ≤(T/2)^2) (hH:1≤H) (he:energy θ≤k*H^2) (sh:|t|≤H)
    (sm:width (fitV k B H) (pop J P) J x≤1/16)
    (rs:frequencyFee (B:=B) P F x r α J (fitV k B H)≤1/16) (y:Vec k) :
    phasePrice P F J x t r α (contour θ y) ν ≤ phaseCeiling P J θ y c κ T:=by
  let u:=contour θ 0
  have d:∀j,pop J P j j=1:=fun j=>(gaussian_class_from_data P data).1 (J j) |>.2
  have radius:=fit_radius_scaled θ 0 t bn hH he sh
  simp only [energy,Pi.zero_apply,zero_pow (by decide:2≠0),sum_const_zero,add_zero,mul_one] at radius
  have hr: tangentRadius u t≤fitV k B H:=
    (le_mul_of_one_le_left (rad_pos u t) (by linarith:1≤B+1)).trans radius
  have m:rawMass J x t θ ≤ exp 1*exp (bil (pop J P) θ θ/2):=by
    rw [←fit_gaussian_real θ t _ d]
    exact (mul_le_mul_of_nonneg_left (fit_gram_real u t _ J x hr sm)
      (norm_nonneg (Complex.exp (correction u t)))).trans_eq (mul_left_comm _ _ _)
  have h0:=scheduled_bill P F J x t r α bn data θ 0 hH he sh (small_total sm)
  simp only [energy,Pi.zero_apply,zero_pow (by decide:2≠0),sum_const_zero,add_zero,
    one_pow,one_mul] at h0
  have q:=chargeAt_bound P F J x t r α wt bn mm θ (h0.trans rs)
  apply (phase_damping P F J x t r α wt kp cp gap bn hH g tp ts θ th he rs mm y).trans
  exact mul_le_mul_of_nonneg_right (q.trans ((mul_le_mul_of_nonneg_left m
    (by norm_num : (0:ℝ)≤2)).trans_eq (mul_assoc 2 _ _).symm)) (exp_nonneg _)
end OrdinaryWildThreeHalves.EvenFit.One.Refit
