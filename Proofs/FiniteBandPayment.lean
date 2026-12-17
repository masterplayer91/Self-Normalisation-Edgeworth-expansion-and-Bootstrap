import FixedTailIntegral
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion

def freqClip {k:ℕ} (T:ℝ) (F:V k→ℂ) (v:V k):ℂ:=if ∀j,|v j|≤T then F v else 0

/-- Frequency truncation inside the existing fixed-tilt inversion theorem.
The characteristic function may return arbitrarily close to one outside the
finite Cramér band. The Gaussian bandwidth pays for that part separately. -/
theorem finite_band_payment {k:ℕ} (F R:V k→ℂ)(mf:Measurable F)(mr:Measurable R)
    {σ T A C:ℝ} (sp:0<σ)(tp:0<T)(fb:∀x,‖F x‖≤A)(rb:∀x,‖R x‖≤C) :
    ∫z,‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k ≤
      (∫z,‖freqClip T F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k)+
        A*((k:ℝ)*σ⁻¹^2/T^2):=by
  let u:=fun z:V k=>σ⁻¹ • z
  have mu:Measurable u:=by dsimp [u];fun_prop
  let E: Set (V k):={z|∃j,T < |σ⁻¹*z j| }
  have me:MeasurableSet E:=by
    have eq:E=⋃j:Fin k,{z : V k | T< |σ⁻¹*z j| }:=by ext x;simp [E]
    rw [eq];exact MeasurableSet.iUnion fun j=>measurableSet_lt measurable_const (measurable_const.mul (measurable_pi_apply j)).abs
  have md:MeasurableSet {z : V k | ∀j,|z j|≤T}:=by
    have eq:{z : V k | ∀j,|z j|≤T}=⋂j:Fin k,{z : V k | |z j|≤T}:=by ext x;simp
    rw [eq];exact MeasurableSet.iInter fun _=>measurableSet_le (measurable_pi_apply _).abs measurable_const
  have mfc:Measurable (freqClip T F):=Measurable.ite md mf measurable_const
  have ap:0≤A:=(norm_nonneg (F 0)).trans (fb 0)
  have sc (z):‖freqClip T F z‖≤A:=by dsimp [freqClip];split <;> simp_all
  have i:Integrable (fun z=>‖freqClip T F (u z)-R (u z)‖) (freq k):=by
    apply (integrable_const (μ:=freq k) (A+C)).mono' (((mfc.comp mu).sub (mr.comp mu)).norm.aestronglyMeasurable)
    exact ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_norm];exact (norm_sub_le ..).trans (add_le_add (sc _) (rb _))
  have j:Integrable (E.indicator (fun _=>A)) (freq k):=(integrable_const _).indicator me
  have pt(z:V k):‖F (u z)-R (u z)‖≤‖freqClip T F (u z)-R (u z)‖+E.indicator (fun _=>A) z:=by
    by_cases hz:z∈E
    · obtain ⟨j,hj⟩:=hz
      have out:¬∀j,|(u z) j|≤T:=fun a=>(not_le.mpr hj) (a j)
      rw [freqClip,if_neg out,indicator_of_mem (show z∈E from ⟨j,hj⟩),zero_sub,norm_neg]
      exact (norm_sub_le ..).trans ((add_le_add_right (fb _) _).trans_eq (add_comm _ _))
    · have yes:∀j,|(u z) j|≤T:=fun j=>le_of_not_gt (fun hj=>hz ⟨j,hj⟩)
      rw [freqClip,if_pos yes,indicator_of_not_mem hz,add_zero]
  have m:=integral_mono_of_nonneg (μ:=freq k) (ae_of_all _ fun z=>norm_nonneg (F (u z)-R (u z)))
    (i.add j) (ae_of_all _ pt)
  simp only [Pi.add_apply] at m
  rw [integral_add i j,integral_indicator me,setIntegral_const] at m
  change _≤(∫z,‖freqClip T F (u z)-R (u z)‖ ∂freq k)+_
  apply m.trans
  exact add_le_add_left (show (freq k).real E • A ≤ A*((k:ℝ)*σ⁻¹^2/T^2) by
    rw [smul_eq_mul,mul_comm];exact mul_le_mul_of_nonneg_left (ProjectedSandwich.noise_tail tp) ap) _

/-- At fixed dimension k one can use a polynomially larger empirical
frequency net and charge its entire complement at most n⁻¹ by a second
Gaussian moment alone. -/
theorem finite_band_price (k:ℕ) {n:ℝ} (n1:1≤n) :
    let σ:=n^(-10:ℝ)
    let T:=n^(11+5*(k:ℝ))
    (sqrt (2*π)*σ)⁻¹^k*((k:ℝ)*σ⁻¹^2/T^2) ≤
     (sqrt (2*π))⁻¹^k*(k:ℝ)*n⁻¹:=by
  intro σ T
  have np:0<n:=by linarith
  have f:(sqrt (2*π)*σ)⁻¹^k=(sqrt (2*π))⁻¹^k*n^(10*(k:ℝ)):=by
    dsimp [σ];rw [mul_inv,mul_pow,←rpow_neg np.le,neg_neg,←rpow_mul_natCast np.le]
  have g:σ⁻¹^2/T^2 = n^(-2-10*(k:ℝ)):=by
    dsimp [σ,T];rw [←rpow_neg np.le,←rpow_mul_natCast np.le,←rpow_mul_natCast np.le,←rpow_sub np]
    congr 1;push_cast;ring
  rw [f,show (k:ℝ)*σ⁻¹^2/T^2=(k:ℝ)*(σ⁻¹^2/T^2) by ring,g]
  have m:n^(10*(k:ℝ))*n^(-2-10*(k:ℝ))≤n⁻¹:=by
    rw [←rpow_add np,show 10*(k:ℝ)+(-2-10*(k:ℝ))=(-2:ℝ) by ring,←rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le n1 (by norm_num)
  calc _=(sqrt (2*π))⁻¹^k*(k:ℝ)*(n^(10*(k:ℝ))*n^(-2-10*(k:ℝ))):=by ring
       _≤_:=mul_le_mul_of_nonneg_left m (by positivity)

#print axioms finite_band_payment
#print axioms finite_band_price
end SelfNormalized.EmpiricalCube
