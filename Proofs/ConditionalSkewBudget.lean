import EmpiricalRankCubic
import ActualEmpiricalLevel
import CubeObservedPrice
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open EmpiricalEndpoint EmpiricalCalibration Experiments Specification

theorem joint_skew_square {p:ℕ}[NeZero p](P:RowLaw p){M:ℝ}(std:standardRows P)(mom:momentBound P 4 M):
    ‖parentThird P‖^2≤(p:ℝ)*M:=by
  let μ:Measure (Vec p):=P
  letI:IsProbabilityMeasure μ:=P.2
  obtain ⟨m4,v4⟩:=norm_moment P (by norm_num:(0:ℝ)≤4) mom
  simp only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at m4 v4
  have pm:0≤(p:ℝ)*M:=(integral_nonneg (fun x:Vec p=>pow_nonneg (norm_nonneg x) 4)).trans v4
  have absx(x:Vec p)(i:Fin p):|x i|≤‖x‖:=norm_le_pi_norm x i
  have v2(k:Fin p):Integrable (fun x:Vec p=>x k^2) μ:=by
    apply ((integrable_const (μ:=μ) (1:ℝ)).add m4).mono' (((measurable_pi_apply k).pow_const (2:ℕ)).aestronglyMeasurable)
    exact ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have z:=pow_le_pow_left₀ (abs_nonneg _) (absx x k) 2;rw [sq_abs] at z
      change x k^2≤1+‖x‖^4
      nlinarith only [z,sq_nonneg (‖x‖^2-1),sq_nonneg ‖x‖]
  have c(i j k:Fin p):|parentThird P i j k|≤sqrt ((p:ℝ)*M):=by
    let m:=parentThird P i j k
    let f:=fun x:Vec p=>x i*x j*x k
    have fi:Integrable f μ:=by
      apply ((integrable_const (μ:=μ) (1:ℝ)).add m4).mono' (by exact (((measurable_pi_apply i).mul (measurable_pi_apply j)).mul (measurable_pi_apply k)).aestronglyMeasurable)
      exact ae_of_all _ fun x=>by
        have h:|f x|≤‖x‖^3:=by
          dsimp [f];rw [abs_mul,abs_mul,show ‖x‖^3=‖x‖*‖x‖*‖x‖ by ring]
          exact mul_le_mul (mul_le_mul (absx x i) (absx x j) (abs_nonneg _) (norm_nonneg x)) (absx x k) (abs_nonneg _) (by positivity)
        change |f x|≤1+‖x‖^4
        by_cases d:‖x‖≤1
        · have z:=pow_le_pow_left₀ (norm_nonneg x) d 3
          nlinarith only [h,z,pow_nonneg (norm_nonneg x) 4]
        · nlinarith only [h,mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge d)) (pow_nonneg (norm_nonneg x) 3)]
    have pw(x:Vec p):2*m*f x≤‖x‖^4+m^2*x k^2:=by
      have d:|x i*x j|≤‖x‖^2:=by rw [abs_mul,pow_two];exact mul_le_mul (absx x i) (absx x j) (abs_nonneg _) (norm_nonneg _)
      have u:=pow_le_pow_left₀ (abs_nonneg _) d 2;rw [sq_abs,←pow_mul] at u
      change (x i*x j)^2≤‖x‖^4 at u
      dsimp only [f];nlinarith only [u,sq_nonneg (x i*x j-m*x k)]
    have z:=integral_mono (fi.const_mul (2*m)) (m4.add ((v2 k).const_mul (m^2))) pw
    change (∫x,2*m*f x ∂μ)≤∫x,‖x‖^4+m^2*x k^2 ∂μ at z
    rw [integral_const_mul,integral_add m4 ((v2 k).const_mul _),integral_const_mul] at z
    have id:(∫x:Vec p,x k^2 ∂μ)=1:=by simpa only [pow_two] using (std k).2
    rw [id,mul_one] at z
    have eq:(∫x,f x ∂μ)=m:=rfl
    rw [eq] at z
    apply le_sqrt_of_sq_le;rw [sq_abs]
    change m^2≤(p:ℝ)*M;linarith only [z,v4]
  have le:‖parentThird P‖≤sqrt ((p:ℝ)*M):=
    (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 (fun i=>(pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2
      (fun j=>(pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 (fun k=>c i j k)))
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (sq_sqrt pm)

theorem scaled_skew_budget {p n:ℕ}[NeZero p](P:RowLaw p){M:ℝ}(std:standardRows P)(mom:momentBound P 4 M):
    ‖(sqrt (n:ℝ))⁻¹ • parentThird P‖^2≤(1+(p:ℝ)*M)/n:=by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)),inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((joint_skew_square P std mom).trans (by linarith)) (by positivity)
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.scaled_skew_budget
