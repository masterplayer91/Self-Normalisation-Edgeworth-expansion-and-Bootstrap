import BandNoise
open MeasureTheory ProbabilityTheory Real Complex Set
open scoped FourierTransform RealInnerProductSpace ENNReal
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary

def normalizedNoise (p:ℕ)(x:EV p):ℝ:=noiseWeight p x/(∫z,noiseWeight p z)
def compactNoise(p:ℕ):Measure (EV p):=volume.withDensity (fun z=>ENNReal.ofReal (normalizedNoise p z))

theorem noise_nonnegative(p:ℕ)(u:EV p):0≤normalizedNoise p u:=div_nonneg (sq_nonneg _) (weight_pos p).le
theorem noise_meas(p:ℕ):Measurable (normalizedNoise p):= ((kernelTransform p).continuous.measurable.norm.pow_const (2:ℕ)).div_const _

instance compactNoise_prob (p:ℕ):IsProbabilityMeasure (compactNoise p):=by
  have iw:Integrable (noiseWeight p):=by simpa only [pow_zero,one_mul] using weight_moment p 0
  have inorm:Integrable (normalizedNoise p):=iw.div_const _
  have u:(∫x,normalizedNoise p x)=1:=by dsimp [normalizedNoise];rw [integral_div,div_self (weight_pos p).ne']
  constructor
  change (volume.withDensity (fun x=>ENNReal.ofReal (normalizedNoise p x))) univ=1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal inorm (ae_of_all _ (noise_nonnegative p)),u,ENNReal.ofReal_one]

theorem compactNoise_moment (p k:ℕ):Integrable (fun x:EV p=>‖x‖^k) (compactNoise p):=by
  unfold compactNoise;rw [integrable_withDensity_iff (noise_meas p).ennreal_ofReal (ae_of_all _ fun x=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (noise_nonnegative _ _)]
  dsimp only [normalizedNoise];simp_rw [←mul_div_assoc];exact (weight_moment p k).div_const _

theorem compactNoise_band (p:ℕ)(t:EV p)(outside:8*Real.pi≤‖t‖):charFun (compactNoise p) t=0:=by
  rw [charFun_apply];unfold compactNoise
  rw [integral_withDensity_eq_integral_toReal_smul (noise_meas p).ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (noise_nonnegative _ _),Complex.real_smul]
  change (∫ x,(normalizedNoise p x:ℂ)*wave x t)=0
  have idt(x): (normalizedNoise p x:ℂ)*wave x t =
      (wave t x*(noiseWeight p x:ℂ))/((∫z,noiseWeight p z:ℝ):ℂ):=by dsimp only [normalizedNoise,wave];rw [real_inner_comm x t,Complex.ofReal_div];ring
  simp_rw [idt];rw [integral_div,weight_fourier_vanish t outside,zero_div]

end SelfNormalized.OrdinaryCLT
