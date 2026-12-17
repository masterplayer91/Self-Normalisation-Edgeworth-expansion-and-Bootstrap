import SelfNormalized.Section817FitDirect
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}

theorem sharp_size (y:Vec k) : size y^3 ≤ √(k:ℝ) * ∑ j, |y j|^3 :=by
  let s:=size y
  have sn:0≤s:=sqrt_nonneg _
  have sqs:s^2=∑ j,y j^2:=sq_sqrt (e_non y)
  have step:=sum_mul_sq_le_sq_mul_sq univ (fun j=>√|y j|) (fun j=>√|y j| *|y j|)
  have q j:√|y j| *(√|y j| *|y j|)=y j^2:=by rw [←mul_assoc,←sq,sq_sqrt (abs_nonneg _),←sq,sq_abs]
  have b j:(√|y j| *|y j|)^2=|y j|^3:=by rw [mul_pow,sq_sqrt (abs_nonneg _)];ring
  simp only [q,b,sq_sqrt (abs_nonneg _),←sqs] at step
  have l:(∑j, |y j|) ≤ √(k:ℝ)*s:=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by positivity),sqs]
    simpa only [sq_abs] using sum_sq (fun j=>|y j|)
  by_cases sp:0<s
  · apply le_of_mul_le_mul_left _ sp
    exact (show s*s^3=(s^2)^2 by ring).le.trans ((step.trans
      (mul_le_mul_of_nonneg_right l (by positivity))).trans_eq (by unfold s;ring))
  · have z:size y=0:=le_antisymm (le_of_not_gt sp) sn
    rw [z,zero_pow (by decide : 3≠0)];positivity

theorem real_rad (θ y:Vec k) (kp:1≤(k:ℝ)) (hn:0≤H)
    (e:energy θ≤k*H^2) (ts:|t|≤H):
    radius (linearWave (contour θ 0) y) (quadraticWave (contour θ 0) t y) ≤
      2*√(k:ℝ)*H*size y:=by
  have lin:‖linearWave (contour θ 0) y‖ ≤ √(k:ℝ)*H*size y:=by
    simp only [linearWave,contour,waveArgument,Pi.zero_apply,Complex.ofReal_zero,
      zero_mul,add_zero,←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    apply abs_le_of_sq_le_sq _ (by unfold size;positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),size,sq_sqrt (e_non _)]
    exact (sum_mul_sq_le_sq_mul_sq univ θ y).trans (mul_le_mul_of_nonneg_right e (e_non _))
  have q:√‖quadraticWave (contour θ 0) t y‖ ≤ √(k:ℝ)*H*size y:=by
    rw [sqrt_le_iff]
    refine ⟨by unfold size;positivity,?_⟩
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),size,sq_sqrt (e_non _),energy,mul_sum]
    refine (norm_sum_le ..).trans (sum_le_sum (fun j _=>?_))
    have hj:|θ j|≤k*H:=by
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      exact ((single_le_sum (s:=univ) (f:=fun l=>θ l^2) (fun _ _=>sq_nonneg _)
        (mem_univ j)).trans e).trans (mul_le_mul_of_nonneg_right
          (le_self_pow₀ kp (by decide)) (sq_nonneg _))
    simp only [norm_mul,norm_div,norm_pow,contour,waveArgument,Pi.zero_apply,Complex.ofReal_zero,
      zero_mul,add_zero,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,sq_abs]
    exact mul_le_mul_of_nonneg_right ((half_le_self (by positivity)).trans
      ((mul_le_mul hj ts (abs_nonneg _) (by positivity)).trans_eq (by ring))) (sq_nonneg _)
  unfold radius
  linarith only [lin,q]

end OrdinaryWildThreeHalves.EvenFit
