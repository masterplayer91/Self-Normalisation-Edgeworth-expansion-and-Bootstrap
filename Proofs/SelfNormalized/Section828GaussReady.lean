import SelfNormalized.Section828GaussResult
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}

open SelfNormalized.Specification (correl)
variable [NeZero p] [NeZero n] {η D:ℝ}

variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ} {d₀ x:Rows n p} {H T:ℝ} {K:NumSpace p→ℝ}

/-- The Gaussian reference is a bounded measurable function of all data,
including singular designs, and is close to the target rank simultaneously
on the good-scatter event. -/
theorem gauss_ready (std:standardRows P) (ep:0<η) (dp:0<D) (ds:4*D≤1/2)
    (ready:ChartReady η D H (correl P) χ) (q:KernelLaw n T w K) (tn:0≤T) (hn:0≤H)
    (le:1/(n:ℝ)^2≤η/(16*p)) (hd:d₀∉badScatter P n D)
    (smooth:∀t∈Icc η (1-η),SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ t))):
    (∀x∉badScatter P n D,∀t∈Icc η (1-η),
      |gaussValue w χ d₀ t x-t|≤(T+16*p)/(n:ℝ)^2) ∧
    (∀t∈Icc η (1-η),Measurable (gaussValue w χ d₀ t) ∧
      Integrable (gaussValue w χ d₀ t) (sample P n) ∧ ∀x,gaussValue w χ d₀ t x∈Icc (0:ℝ) 1):=by
  have nd:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  constructor
  · intro x hx t ht
    have nx:‖scatterEntry (normalizedRows x)-correl P‖≤D/3:=not_not.mp hx
    have hit:=(ready le x (nx.trans (by linarith)) t ht w q.wc q.bd).2.1
    have one:χ (shift d₀ x)=1:=by
      apply (hit (shift d₀ x) ?_).1
      intro i j
      simpa [shift,center,sub_eq_add_neg] using shift_inside dp hd hx i j
    have close:chartWidth x t 0=exactWidth x t 0:=
      (hit 0 (fun _ _=>by simpa using dp)).2
    refine gaussValue_bound q tn hn (smooth t ht) one close (ep.trans_le ht.1)
      (by linarith [ht.2]) ?_
    intro i
    let S:=scatterEntry (normalizedRows x)-correl P
    have h:‖S i i‖≤D/3:=(norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans nx)
    simp only [S,Real.norm_eq_abs,Pi.sub_apply,(std i).2] at h
    change 1/2≤scatterEntry (normalizedRows x) i i
    linarith only [(abs_le.mp h).1,ds]
  intro t ht
  have clip:=(ready le d₀ nd t ht w q.wc q.bd).1
  exact ⟨gaussValue_measurable hn (smooth t ht),
    gaussValue_integrable P q hn (smooth t ht) clip,gaussValue_unit q hn (smooth t ht) clip⟩

#print axioms gauss_ready
end SelfNormalized.TwoRunBounds.Pop
end
