import BandKernelIdentity
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
open MeasureTheory ProbabilityTheory Real Complex Set
open scoped FourierTransform RealInnerProductSpace BigOperators SchwartzMap ComplexConjugate ENNReal
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary

def bump (p:ℕ):ContDiffBump (0:EV p):=⟨1,2,by norm_num,by norm_num⟩

def realBump (p:ℕ):EV p→ℂ:=fun z=>((bump p z:ℝ):ℂ)

theorem realBump_smooth (p:ℕ):ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (realBump p):=Complex.ofRealCLM.contDiff.comp (bump p).contDiff

theorem realBump_compact (p:ℕ):HasCompactSupport (realBump p):= (bump p).hasCompactSupport.comp_left rfl

def bumpSchwartz(p:ℕ):SchwartzMap (EV p) ℂ where
  toFun:=realBump p
  smooth':=realBump_smooth p
  decay':=by
    intro k n
    have ii:Continuous (fun z:EV p=>‖z‖^k*‖iteratedFDeriv ℝ n (realBump p) z‖):=(continuous_norm.pow _).mul (((realBump_smooth p).continuous_iteratedFDeriv (by exact_mod_cast (le_top:(n:ℕ∞)≤⊤))).norm)
    have cp:HasCompactSupport (fun z:EV p=>‖z‖^k*‖iteratedFDeriv ℝ n (realBump p) z‖):=
      HasCompactSupport.mul_left ((realBump_compact p).iteratedFDeriv n).norm
    obtain ⟨C,bd⟩:=ii.bounded_above_of_compact_support cp
    exact ⟨C,fun z=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z) k) (norm_nonneg _))] using bd z⟩

def kernelTransform (p:ℕ):SchwartzMap (EV p) ℂ:=SchwartzMap.fourierTransformCLM ℂ (bumpSchwartz p)

theorem transform_conj {p:ℕ}(x:EV p):kernelTransform p (-x)=conj (kernelTransform p x):=by
  change 𝓕 (realBump p) (-x)=conj (𝓕 (realBump p) x)
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq',←integral_conj]
  apply integral_congr_ae;filter_upwards with y
  simp only [smul_eq_mul,map_mul,realBump,Complex.conj_ofReal,←Complex.exp_conj,Complex.conj_I,inner_neg_right]
  congr 2;push_cast;ring

def noiseWeight(p:ℕ)(z:EV p):ℝ:=‖kernelTransform p z‖^2

theorem weight_moment (p k:ℕ):Integrable (fun z:EV p=>‖z‖^k*noiseWeight p z):=by
  let f:=kernelTransform p
  let C:=SchwartzMap.seminorm ℝ 0 0 f
  have hi:= (f.integrable_pow_mul volume k).const_mul C
  apply hi.mono' (show Continuous (fun z:EV p=>‖z‖^k*noiseWeight p z) from (continuous_norm.pow _).mul (f.continuous.norm.pow _)).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤‖z‖^k*noiseWeight p z from mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
  change ‖z‖^k*‖f z‖^2≤C*(‖z‖^k*‖f z‖)
  have bd:=f.norm_le_seminorm ℝ z
  nlinarith only [mul_le_mul_of_nonneg_right bd (mul_nonneg (pow_nonneg (norm_nonneg z) k) (norm_nonneg (f z)))]

theorem kernel_identity_real (p:ℕ)(t:EV p):
    (∫x,wave t x*((noiseWeight p x:ℝ):ℂ))=
      ∫y,(realBump p y)*(realBump p (y+(2*Real.pi)⁻¹ • t)):=by
  have h:=kernel_identity (realBump p) (realBump_smooth p).continuous (bumpSchwartz p).integrable (kernelTransform p).continuous (kernelTransform p).integrable t
  apply Eq.trans ?_ h
  apply integral_congr_ae;filter_upwards with x
  change wave t x*↑(‖kernelTransform p x‖^2)=wave t x*((kernelTransform p x)*(kernelTransform p (-x)))
  rw [transform_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem weight_pos (p:ℕ):0<∫x,noiseWeight p x:=by
  have b0:bump p (0:EV p)=1:=(bump p).one_of_mem_closedBall (Metric.mem_closedBall_self (bump p).rIn_pos.le)
  have db:Continuous (fun y:EV p=>(bump p y)^2):=((bump p).contDiff (n:=0)).continuous.pow 2
  have compact:HasCompactSupport (fun y:EV p=>(bump p y)^2):=by simpa only [pow_two] using (HasCompactSupport.mul_left (f:=fun y:EV p=>bump p y) (bump p).hasCompactSupport)
  have pp:=db.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=volume) compact (fun y=>sq_nonneg _) (x:=(0:EV p)) (by rw [b0];norm_num)
  have take:=kernel_identity_real p 0
  simp only [wave,inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,smul_zero,add_zero,realBump,←Complex.ofReal_mul,integral_complex_ofReal] at take
  rw [Complex.ofReal_inj] at take;rw [take];simpa only [pow_two] using pp

theorem weight_fourier_vanish {p:ℕ}(t:EV p)(far:8*Real.pi≤‖t‖):
    (∫x,wave t x*((noiseWeight p x:ℝ):ℂ))=0:=by
  rw [kernel_identity_real];apply integral_eq_zero_of_ae;filter_upwards with y
  let s:=(2*Real.pi)⁻¹ • t
  have rs:4≤‖s‖:=by
    dsimp [s];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity:0<(2*Real.pi)⁻¹),←div_eq_inv_mul,le_div_iff₀ (by positivity)]
    linarith only [far]
  by_cases high:2≤‖y‖
  · have b:bump p y=0:=(bump p).zero_of_le_dist (by simpa [bump,dist_zero_right] using high)
    simp [realBump,b]
  · have dist:2≤‖y+s‖:=by have l:‖s‖≤‖y+s‖+‖y‖:=by simpa using norm_sub_le (y+s) y
                          linarith
    have b:bump p (y+s)=0:=(bump p).zero_of_le_dist (by simpa [bump,dist_zero_right] using dist)
    change realBump p y*((bump p (y+s):ℝ):ℂ)=0;rw [b];simp

end SelfNormalized.OrdinaryCLT
