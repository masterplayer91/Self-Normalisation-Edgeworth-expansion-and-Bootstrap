import FullTail
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.PhysicalTail
open SelfNormalized.Deletion
/-- Uniform bounds at the inverse tilt scale for an opposite block of size at least m/3. -/
theorem window_eval {m l t B r:ℝ} (mp:0<m) (tp:0<t) (tm:t≤m) (block:m≤3*l)
    (Bp:0<B) (r0:0≤r) (r1:r<1) :
  let h:=(sqrt m)⁻¹
  let N:=B^2/h^2
  let d:=(1-r^2)/8
  let c:=l*d/N
  exp (1/2)*((sqrt (2*π))⁻¹*((1/t)*sqrt (π/c))+exp (-c*N)) ≤
    (exp (1/2)*((sqrt (2*π))⁻¹*sqrt (π/(d/(3*B^2)))+3/d))/t := by
  intro h N d c
  have hp:0<h := inv_pos.mpr (sqrt_pos.mpr mp)
  have np:0<N := div_pos (sq_pos_of_pos Bp) (sq_pos_of_pos hp)
  have dp:0<d := by dsimp only [d];nlinarith [mul_pos (sub_pos.mpr r1) (show 0<1+r by linarith)]
  have lp:0<l := by linarith
  have b2:0<B^2 := sq_pos_of_pos Bp
  have idn : N=B^2*m := by dsimp only [N,h];rw [inv_pow,div_inv_eq_mul,sq_sqrt mp.le]
  have cp:0<c := div_pos (mul_pos lp dp) np
  have c0:0<d/(3*B^2) := by positivity
  have low:d/(3*B^2)≤c := by dsimp only [c];rw [idn];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
                             nlinarith [mul_le_mul_of_nonneg_left block (mul_nonneg dp.le b2.le)]
  have upper:=sqrt_le_sqrt ((div_le_div_iff₀ cp c0).mpr (mul_le_mul_of_nonneg_left low pi_pos.le))
  have upE : exp (-c*N)≤(3/d)/t := by
    have id : -c*N= -(l*d) := by dsimp [c];field_simp
    rw [id,Real.exp_neg,inv_eq_one_div]
    apply (div_le_div_iff₀ (exp_pos _) tp).mpr
    have ee := add_one_le_exp (l*d)
    rw [div_mul_eq_mul_div,le_div_iff₀ dp]
    nlinarith [mul_le_mul_of_nonneg_right (tm.trans block) dp.le]
  calc
    _ ≤ exp (1/2)*(((sqrt (2*π))⁻¹*sqrt (π/(d/(3*B^2))))/t+(3/d)/t) := by
      apply mul_le_mul_of_nonneg_left (add_le_add _ upE) (exp_pos _).le
      calc _ ≤ (sqrt (2*π))⁻¹*((1/t)*sqrt (π/(d/(3*B^2)))) := by gcongr
           _ = _ := by ring
    _ = _ := by ring

/-- Precise normal tail conversion for t≥1 using the actual standard Gaussian law. -/
theorem mills_eval {t:ℝ} (ht:1≤t) :
    exp (-(t^2)/2)/t ≤ 2*sqrt (2*π)*gaussianTail t := by
  have tp:0<t:=lt_of_lt_of_le (by norm_num) ht
  have Q : CriticalProducts.survival (gaussianReal 0 1) t = gaussianTail t := by
    unfold CriticalProducts.survival gaussianTail
    rw [←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one];rfl
  have v:=GaussianTailMoment.mills_lower t
  rw [Q,ScalarEdgeworth.density_closed] at v
  have gp:0≤gaussianTail t := ENNReal.toReal_nonneg
  have sp:0<sqrt (2*π) := by positivity
  have hq:1+t^2≤2*t^2 := by nlinarith [sq_nonneg (t-1)]
  have vv:=v.trans (mul_le_mul_of_nonneg_right hq gp)
  have eq : t*((sqrt (2*π))⁻¹*exp (-(t^2)/2)) = t*exp (-(t^2)/2)/sqrt (2*π) := by ring
  rw [eq,div_le_iff₀ sp] at vv
  rw [div_le_iff₀ tp]
  apply (mul_le_mul_iff_of_pos_left tp).mp;convert vv using 1 <;> ring

theorem exponent_eval {m t:ℝ} (mp:0<m) :
    m*((((sqrt m)⁻¹*t)^2)/2)-t*t= -t^2/2 := by
  rw [mul_pow,inv_pow,sq_sqrt mp.le];field_simp;ring
end SelfNormalized.PhysicalTail
end
