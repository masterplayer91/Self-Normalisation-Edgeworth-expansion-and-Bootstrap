import SelfNormalized.Section828GaussBase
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

/-- The translated Gaussian integral is a probability-weighted box
trial. This bound does not require an invertible empirical scatter. -/
theorem gaussValue_unit (q:KernelLaw n T w K) (hn:0≤H)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (clip:∀v,χ v∈Icc (0:ℝ) 1) (x:Rows n p):
    gaussValue w χ d₀ a x∈Icc (0:ℝ) 1:=by
  let ψ:=fun v=>chartWidth d₀ a (v+shift d₀ x)
  let γ:=fun v=>χ (v+shift d₀ x)
  let f:=fun g=>(bandTrial 4 n (boxProfile w γ ψ) (gaussPlane x g)).re
  have bd(g):f g∈Icc (0:ℝ) 1:=by
    rw [show f g=(bandTrial 4 n (boxProfile w γ ψ) (gaussPlane x g)).re from rfl,box_identity q]
    have h:γ (gaussPlane x g).2∈Icc (0:ℝ) 1:=clip _
    exact ⟨mul_nonneg h.1 (q.box_unit _ _).1,mul_le_one₀ h.2 (q.box_unit _ _).1 (q.box_unit _ _).2⟩
  obtain ⟨i,e⟩:=gaussian_trial x hn (anchor_smooth hf x)
  rw [anchored_shift,e]
  change (∫g,f g ∂gaussRows n) ∈ Icc (0:ℝ) 1
  refine ⟨integral_nonneg (fun g=>(bd g).1),?_⟩
  exact (integral_mono i (integrable_const (1:ℝ)) (fun g=>(bd g).2)).trans_eq (by simp)

theorem gaussValue_bound (q:KernelLaw n T w K) (tn:0≤T) (hn:0≤H)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (unit:χ (shift d₀ x)=1) (close:chartWidth x a 0=exactWidth x a 0)
    (ap:0<a) (au:a<1) (diag:∀j,1/2≤sampleScatter (normalizedRows x) j j):
    |gaussValue w χ d₀ a x-a|≤(T+16*p)/(n:ℝ)^2:=by
  rw [anchored_shift]
  refine gaussian_box q tn hn (anchor_smooth hf x) ?_ ?_ ap au diag
  · simpa using unit
  intro i
  rw [chart_shift,close,sub_self,abs_zero]
  positivity

#print axioms gaussValue_unit
#print axioms gaussValue_bound
end SelfNormalized.TwoRunBounds.Pop
end
