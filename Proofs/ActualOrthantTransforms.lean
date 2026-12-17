import AffineLiftBand
import FiniteBandInversion
import FixedDesmoothing
open MeasureTheory ProbabilityTheory Real Complex Set Finset
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion ProjectionDisk

def normalizedSum {k n Ω}(W:Ω→V k)(x:Fin n→Ω):V k:=fun j=>(∑i,W (x i) j)/sqrt n

theorem normalizedSum_measurable {k n Ω}[MeasurableSpace Ω] (W:Ω→V k)(wm:Measurable W):
    Measurable (normalizedSum (n:=n) W):=by
  apply measurable_pi_lambda;intro j
  exact (Finset.measurable_sum _ (fun i _=>((measurable_pi_apply j).comp wm).comp (measurable_pi_apply i))).div_const _

def transformedLaw {k n:ℕ}{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(W:Ω→V k):Measure (V k):=
  (Measure.pi (fun _:Fin n=>μ)).map (normalizedSum W)

theorem transformedLaw_probability {k n Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (W:Ω→V k)(wm:Measurable W):IsProbabilityMeasure (transformedLaw (n:=n) μ W):=by
  haveI : IsProbabilityMeasure (Measure.pi (fun _:Fin n=>μ)):=Measure.pi.instIsProbabilityMeasure _
  exact isProbabilityMeasure_map (normalizedSum_measurable W wm).aemeasurable

def mixLaws {Ω}[MeasurableSpace Ω](P Q:Measure Ω):Measure Ω:=
  (2:ℝ≥0∞)⁻¹ • P + (2:ℝ≥0∞)⁻¹ • Q

instance mixture_probability {Ω}[MeasurableSpace Ω](P Q:Measure Ω)[IsProbabilityMeasure P][IsProbabilityMeasure Q]:
    IsProbabilityMeasure (mixLaws P Q):=by
  constructor;unfold mixLaws
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,measure_univ,measure_univ,smul_eq_mul,mul_one]
  simpa using ENNReal.inv_two_add_inv_two

theorem mix_real {Ω}[MeasurableSpace Ω](P Q:Measure Ω)[IsProbabilityMeasure P][IsProbabilityMeasure Q](E:Set Ω):
    (mixLaws P Q).real E=(P.real E+Q.real E)/2:=by
  unfold Measure.real mixLaws
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul]
  norm_num;ring

def contourLoad {k Ω}(W:Ω→V k)(a ξ:V k)(x:Ω):ℂ:=∑j,contour a ξ j*(W x j:ℂ)

theorem contourLoad_measurable {k Ω}[MeasurableSpace Ω](W:Ω→V k)(wm:Measurable W)(a ξ:V k):
    Measurable (contourLoad W a ξ):=Finset.measurable_sum _ (fun i _=>measurable_const.mul (((measurable_pi_apply i).comp wm).complex_ofReal))

theorem actual_nfold_transform {k n Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (W:Ω→V k)(wm:Measurable W)(a ξ:V k):
    transform (transformedLaw (n:=n) μ W) (fun _=>1) id a ξ=
      (∫x,Complex.exp (contourLoad W a ξ x/(sqrt n:ℝ)) ∂μ)^n:=by
  rw [transform_as_laplace];simp only [id,ofReal_one,one_mul]
  unfold transformedLaw;rw [integral_map (normalizedSum_measurable W wm).aemeasurable
     (show AEStronglyMeasurable (fun x:V k=>Complex.exp (∑j,contour a ξ j*(x j:ℂ))) _ by apply Continuous.aestronglyMeasurable;fun_prop)]
  have eq(x:Fin n→Ω): (∑j,contour a ξ j*(normalizedSum W x j:ℂ))=∑i,contourLoad W a ξ (x i)/(sqrt n:ℝ):=by
    unfold normalizedSum contourLoad;push_cast
    simp_rw [mul_div_assoc',Finset.mul_sum,Finset.sum_div];rw [Finset.sum_comm]
  simp_rw [eq,Complex.exp_sum]
  letI :MeasureSpace Ω:=⟨μ⟩
  letI :IsProbabilityMeasure (volume:Measure Ω):=inferInstanceAs (IsProbabilityMeasure μ)
  simpa only [Fintype.card_fin] using integral_fintype_prod_eq_pow (Fin n) (fun x=>Complex.exp (contourLoad W a ξ x/(sqrt n:ℝ)))

theorem transform_mixture {k}(P Q:Measure (V k)) (a ξ:V k)
    (iP:Integrable (fun x=>Real.exp (dot a x)) P)(iQ:Integrable (fun x=>Real.exp (dot a x)) Q):
    transform (mixLaws P Q) (fun _=>1) id a ξ=
      (transform P (fun _=>1) id a ξ+transform Q (fun _=>1) id a ξ)/2:=by
  let f:=fun x:V k=>((Real.exp (dot a x):ℝ):ℂ)*Complex.exp ((dot x ξ:ℂ)*Complex.I)
  have nor(x:V k):‖f x‖=Real.exp (dot a x):=by
    dsimp only [f];rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have meas:Measurable f:=by dsimp [f,dot];fun_prop
  have ip:=iP.mono' meas.aestronglyMeasurable (ae_of_all _ fun x=>(nor x).le)
  have iq:=iQ.mono' meas.aestronglyMeasurable (ae_of_all _ fun x=>(nor x).le)
  have eq(T:Measure (V k)):transform T (fun _=>1) id a ξ=∫x,f x ∂T:=by
    unfold transform;apply integral_congr_ae;apply ae_of_all;intro x
    change ((1*Real.exp (dot a x):ℝ):ℂ)*_ = _;rw [one_mul];rfl
  rw [eq,eq,eq,mixLaws,integral_add_measure (ip.smul_measure (by simp)) (iq.smul_measure (by simp)),integral_smul_measure,integral_smul_measure]
  norm_num [Complex.real_smul];ring

#print axioms actual_nfold_transform
#print axioms transform_mixture
end SelfNormalized.EmpiricalCube
