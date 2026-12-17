import SelfNormalized.Section828GaussMark
import SelfNormalized.Section828GaussUnit
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}

variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ} {d₀ x:Rows n p} {H T:ℝ} {K:NumSpace p→ℝ}

variable [NeZero p] [NeZero n]

theorem gaussValue_measurable (hn:0≤H)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a))):
    Measurable (gaussValue w χ d₀ a):=by
  obtain ⟨_,_,wt⟩:=anchored_weight zero_lt_one hn hf
  have h:Measurable (fun y:Rows n p × RankPlane p=>anchored w χ d₀ a y.2*gaussOsc y.2 y.1):=
    (wt.1.comp measurable_snd).mul (gaussOsc_cont n p).measurable
  exact Complex.continuous_re.measurable.comp (h.stronglyMeasurable.integral_prod_right'.measurable)

theorem gaussValue_integrable (P:RowLaw p) (q:KernelLaw n T w K) (hn:0≤H)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (clip:∀v,χ v∈Icc (0:ℝ) 1):
    Integrable (gaussValue w χ d₀ a) (sample P n):=by
  refine (integrable_const (1:ℝ)).mono' (gaussValue_measurable hn hf).aestronglyMeasurable ?_
  filter_upwards with x
  have h:=gaussValue_unit q hn hf clip x
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem anchored_mark_close (q:KernelLaw n T w K) (tn:0≤T) (hn:0≤H)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (unit:χ (shift d₀ x)=1) (close:chartWidth x a 0=exactWidth x a 0)
    (ap:0<a) (au:a<1) (diag:∀j,1/2≤sampleScatter (normalizedRows x) j j):
    |(∫z,anchored w χ d₀ a z * markJet z x).re-commonBias w χ d₀ a x|≤(T+16*p)/(n:ℝ)^2:=by
  rw [anchored_mark hn hf,sub_right_comm,add_sub_cancel_left,abs_sub_comm]
  exact gaussValue_bound q tn hn hf unit close ap au diag

theorem anchored_mark_uniform {J:ℝ} (q:KernelLaw n T w K) (hn:0≤H)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (clip:∀v,χ v∈Icc (0:ℝ) 1) (ha:a∈Icc (0:ℝ) 1)
    (bd:|commonBias w χ d₀ a x|≤J):
    |(∫z,anchored w χ d₀ a z * markJet z x).re|≤J+1:=by
  rw [anchored_mark hn hf,abs_le]
  have g:=gaussValue_unit q hn hf clip x
  constructor<;>linarith only [g.1,g.2,ha.1,ha.2,(abs_le.mp bd).1,(abs_le.mp bd).2]

#print axioms gaussValue_integrable
#print axioms anchored_mark_close
#print axioms anchored_mark_uniform
end SelfNormalized.TwoRunBounds.Pop
end
