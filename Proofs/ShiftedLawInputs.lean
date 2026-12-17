import CovarianceFourier
import ActualOrthantTransforms
open MeasureTheory ProbabilityTheory Real Complex Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion ProjectionDisk

theorem transform_measurable {k}(P:Measure (V k))[IsProbabilityMeasure P](a:V k):
    Measurable (transform P (fun _=>1) id a):=by
  have eq:transform P (fun _=>1) id a=fun ξ=>∫x:V k,Complex.exp (∑j,contour a ξ j*(x j:ℂ)) ∂P:=by
    funext ξ;rw [transform_as_laplace];simp
  rw [eq];apply StronglyMeasurable.measurable;apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  dsimp [Function.uncurry,contour];fun_prop

theorem transform_total {k}(P:Measure (V k)) (a ξ:V k)
    (pay:Integrable (fun x=>Real.exp (dot a x)) P):
    ‖transform P (fun _=>1) id a ξ‖≤(∫x,Real.exp (dot a x) ∂P):=by
  unfold transform
  apply norm_integral_le_of_norm_le pay;apply ae_of_all;intro x
  change ‖((1*Real.exp (dot a x):ℝ):ℂ)*Complex.exp ((dot x ξ:ℂ)*Complex.I)‖≤_
  rw [one_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem transform_zero {k}(P:Measure (V k))(a:V k):
    transform P (fun _=>1) id a 0=((∫x,Real.exp (dot a x) ∂P):ℝ):=by
  unfold transform;change (∫x,((1*Real.exp (dot a x):ℝ):ℂ)*Complex.exp ((dot x 0:ℂ)*Complex.I) ∂P)=_
  simp only [show ∀x:V k,dot x (0:V k)=0 by simp [dot],ofReal_zero,zero_mul,Complex.exp_zero,mul_one,one_mul,integral_complex_ofReal]

theorem gaussian_tilt_integrable {k}(A:Matrix (Fin k) (Fin k) ℝ)(a:V k):
    Integrable (fun x=>Real.exp (dot a x)) (ProjectedSandwich.factorLaw A):=by
  apply Integrable.of_integral_ne_zero;intro zero
  have gz:=gaussian_physical_transform A a (0:V k)
  rw [transform_zero,zero,ofReal_zero] at gz
  exact Complex.exp_ne_zero _ gz.symm

theorem true_tilt_integral {k n:ℕ}{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (W:Ω→V k)(wm:Measurable W)(H:ℝ)
    (bd:∀x,|(sqrt (n:ℝ))⁻¹*linLoad W 1 x|≤H):
    let P:=transformedLaw (n:=n) μ W
    Integrable (fun x=>Real.exp (dot 1 x)) P ∧
      (∫x,Real.exp (dot 1 x) ∂P)=(∫x,Real.exp ((sqrt (n:ℝ))⁻¹*linLoad W 1 x) ∂μ)^n:=by
  intro P
  let v:=fun x=>(sqrt (n:ℝ))⁻¹*linLoad W 1 x
  have vm:Measurable v:=measurable_const.mul (Finset.measurable_sum _ (fun j _=>measurable_const.mul ((measurable_pi_apply j).comp wm)))
  have ie:Integrable (fun x=>Real.exp (v x)) μ:=(integrable_const (μ:=μ) (Real.exp H)).mono' vm.exp.aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (bd x)))
  have zp:0<(∫x,Real.exp (v x) ∂μ)^n:=pow_pos (integral_exp_pos ie) _
  have e:=actual_nfold_transform (n:=n) μ W wm 1 (0:V k)
  have eq(x):contourLoad W 1 (0:V k) x/(sqrt (n:ℝ):ℂ)=(v x:ℂ):=by
    dsimp only [contourLoad,contour,v,linLoad];simp;push_cast;ring
  simp only [eq,←Complex.ofReal_exp,integral_complex_ofReal,←ofReal_pow] at e
  rw [transform_zero] at e
  have value: (∫x,Real.exp (dot 1 x) ∂P)=(∫x,Real.exp (v x) ∂μ)^n:=by exact_mod_cast e
  exact ⟨Integrable.of_integral_ne_zero (value.trans_ne zp.ne'),value⟩

theorem mix_integrable {Ω}[MeasurableSpace Ω](P Q:Measure Ω){f:Ω→ℝ}(i:Integrable f P)(j:Integrable f Q):
  Integrable f (mixLaws P Q):=(i.smul_measure (by simp)).add_measure (j.smul_measure (by simp))

#print axioms true_tilt_integral
end SelfNormalized.EmpiricalCube
