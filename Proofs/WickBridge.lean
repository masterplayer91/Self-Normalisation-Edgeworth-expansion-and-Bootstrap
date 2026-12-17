import RareGaussian
import GaussianAnalytic
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.GaussianAnalytic
open SelfNormalized.Occupancy SelfNormalized.RareGaussian

theorem wick_eq {k:ℕ} (z : Fin k→ℂ) (x:Fin k→ℝ) :
  wickIntegrand (fun i=>(z i).re) (fun i=>(z i).im) x =
  Complex.exp (∑ i,(z i*(x i:ℂ)-z i^2/2)) := by
  unfold wickIntegrand;apply congrArg Complex.exp
  have re (i:Fin k) : (z i*(x i:ℂ)-z i^2/2).re = (z i).re*x i - ((z i).re^2-(z i).im^2)/2 := by
    simp [pow_two,div_eq_mul_inv,Complex.mul_re,Complex.mul_im]
  have im (i:Fin k) : (z i*(x i:ℂ)-z i^2/2).im = (z i).im*x i - (z i).re*(z i).im := by
    simp [pow_two,div_eq_mul_inv,Complex.mul_re,Complex.mul_im];ring
  apply Complex.ext
  · rw [Complex.re_sum];simp only [re,aff,var,zero_add];rw [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_sub_distrib]
  · rw [Complex.im_sum];simp only [im,aff,zero_add,Finset.sum_sub_distrib]

theorem wick_entire {k : ℕ} (E : Set (Fin k→ℝ)) : AnalyticOnNhd ℂ
   (fun z : Fin k→ℂ => ∫ x in E,wickIntegrand (fun j=>(z j).re) (fun j=>(z j).im) x ∂gaussianColumn k) univ := by
  simp_rw [wick_eq];exact gaussian_wick E

theorem wick_real {k : ℕ} (E : Set (Fin k→ℝ)) (mE : MeasurableSet E) (u:Fin k→ℝ) :
    (∫ x in E,wickIntegrand u 0 x ∂gaussianColumn k)=((gaussianColumn k).real {x | u+x∈E}:ℂ) := by
  have v := real_trace E mE u
  simp_rw [←wick_eq] at v
  simpa only [Complex.ofReal_re,Complex.ofReal_im] using v
end SelfNormalized.GaussianAnalytic
end
