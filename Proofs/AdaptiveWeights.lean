import AdaptiveSources
import IidTilt
open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace SelfNormalized.AdaptiveMarks
/-- Converts the three true exponential moments into the two moments used for
conditional window integration, without differentiating the transform. -/
theorem mark_integrals {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (V:Ω→ℝ)
    (vm:Measurable V) {L scale H C E:ℝ} (Lp:0<L) (scalep:0<scale) (Hn:0≤H) (bd:∀y,|V y|≤H)
    (plus:L*(∫ y,exp (2*scale*V y) ∂μ)≤C) (minus:L*(∫ y,exp (-(2*scale*V y)) ∂μ)≤C)
    (delta:L*(∫ y,exp (2*scale*V y) ∂μ)+L*(∫ y,exp (-(2*scale*V y)) ∂μ)-2*L≤E):
    L*(∫ y,exp (scale*|V y|) ∂μ)≤2*C ∧
    L*scale^2*(∫ y,(V y)^2*exp (scale*|V y|) ∂μ)≤4*E:=by
  let P:=fun y=>exp (2*scale*V y)
  let N:=fun y=>exp (-(2*scale*V y))
  let W:=fun y=>exp (scale*|V y|)
  have pr (y): 2*scale*V y≤2*scale*H:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bd y)) (by positivity)
  have mr (y): -(2*scale*V y)≤2*scale*H:=by have h:=mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (bd y)) (show 0≤2*scale by positivity);linarith
  have pi:Integrable P μ:=(integrable_const (μ:=μ) (exp (2*scale*H))).mono' (measurable_const.mul vm).exp.aestronglyMeasurable
    (ae_of_all _ fun y=>by dsimp [P];rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (pr y))
  have ni:Integrable N μ:=(integrable_const (μ:=μ) (exp (2*scale*H))).mono' (measurable_const.mul vm).neg.exp.aestronglyMeasurable
    (ae_of_all _ fun y=>by dsimp [N];rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (mr y))
  have ub (y):W y≤exp (scale*H):=exp_le_exp.mpr (mul_le_mul_of_nonneg_left (bd y) scalep.le)
  have wi:Integrable W μ:=(integrable_const (μ:=μ) (exp (scale*H))).mono' (measurable_const.mul vm.abs).exp.aestronglyMeasurable
    (ae_of_all _ fun y=>by change ‖exp _‖≤_;rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact ub y)
  have m2:Integrable (fun y=>V y^2*W y) μ:=(integrable_const (μ:=μ) (H^2*exp (scale*H))).mono'
    ((vm.pow_const 2).mul (measurable_const.mul vm.abs).exp).aestronglyMeasurable (ae_of_all _ fun y=>by
      change ‖V y^2*W y‖≤_;rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
      have q:=pow_le_pow_left₀ (abs_nonneg _) (bd y) 2;rw [sq_abs] at q;exact mul_le_mul q (ub y) (exp_pos _).le (sq_nonneg _))
  have weak (y):W y≤P y+N y:=by
    rcases le_total 0 (V y) with h|h
    · dsimp [W,P,N];rw [abs_of_nonneg h];exact (exp_le_exp.mpr (by nlinarith only [mul_nonneg scalep.le h])).trans (le_add_of_nonneg_right (exp_pos _).le)
    · dsimp [W,P,N];rw [abs_of_nonpos h];exact (exp_le_exp.mpr (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos scalep.le h])).trans (le_add_of_nonneg_left (exp_pos _).le)
  have str (y):scale^2*(V y^2*W y)≤4*((P y+N y)-2):=by
    have e:=square_mark_envelope (scale*V y)
    rw [abs_mul,abs_of_pos scalep,mul_pow] at e
    dsimp [W,P,N];convert e using 1 <;> ring_nf
  have b1:=integral_mono wi (pi.add ni) weak
  change (∫y,W y ∂μ)≤∫y,P y+N y ∂μ at b1
  rw [integral_add pi ni] at b1
  have b2:=integral_mono (m2.const_mul (scale^2)) (((pi.add ni).sub (integrable_const (2:ℝ))).const_mul 4) str
  change (∫y,scale^2*(V y^2*W y) ∂μ)≤(∫y,(4:ℝ)*((P y+N y)-2) ∂μ) at b2
  rw [integral_const_mul,integral_const_mul,integral_sub (show Integrable (fun y=>P y+N y) μ from pi.add ni) (integrable_const (2:ℝ)),integral_add pi ni,integral_const,measureReal_univ_eq_one,one_smul] at b2
  have ee:=mul_le_mul_of_nonneg_left b1 Lp.le
  have ff:=mul_le_mul_of_nonneg_left b2 Lp.le
  change L*(∫y,P y ∂μ)≤C at plus;change L*(∫y,N y ∂μ)≤C at minus
  change L*(∫y,P y ∂μ)+L*(∫y,N y ∂μ)-2*L≤E at delta
  constructor
  · rw [mul_add] at ee;linarith only [ee,plus,minus]
  · calc
      L*scale^2*(∫y,V y^2*W y ∂μ)=L*(scale^2*(∫y,V y^2*W y ∂μ)):=by ring
      _ ≤ L*(4*((∫y,P y ∂μ)+(∫y,N y ∂μ)-2)):=ff
      _ = 4*(L*(∫y,P y ∂μ)+L*(∫y,N y ∂μ)-2*L):=by ring
      _ ≤ _ :=by gcongr
end SelfNormalized.AdaptiveMarks
end
