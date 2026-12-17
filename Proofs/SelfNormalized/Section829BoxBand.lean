import SelfNormalized.Section829BoxShift
import SelfNormalized.Section829BoxJoint
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws SelfNormalized.CubeDensityChart
variable {n p:ℕ} {R:Entries p} {κ U D L η ε:ℝ} {x:Rows n p}
open SelfNormalized.Specification (correl)
variable [NeZero p] [NeZero n] {P:RowLaw p}
    {A F s T:ℝ} {w:NumSpace p→ℂ} {K:NumSpace p→ℝ}
    {χ:ScatterSpace p→ℝ} {d₀:Rows n p} {f:Rows n p→ℝ}

/-- The scatter cutoff extends the chart profile globally, including
points where the unlocalized widths need not be positive. -/
theorem shifted_band (cor:Correlation (correl P) κ U) (kp:0<κ)
    (dp:0<D) (ds:4*D≤1/2) (sm:36*(p:ℝ)*(4*D)≤κ/2)
    (chart:BoxChart (correl P) η (4*D) L)
    (hd:d₀∉badScatter P n D) (cut:∀v,2*D<‖v‖→χ v=0)
    (cb:∀v,χ v∈Icc (0:ℝ) 1) (cl:∀v t,|χ v-χ t|≤A*‖v-t‖) (an:0≤A)
    (fc:∀x,f x∈Icc η (1-η)) (fl:∀x y,|f x-f y|≤F*‖nonlin x-nonlin y‖) (fn:0≤F)
    (law:KernelLaw n T w K)
    (large:1+(p:ℝ)*8≤n) (budget:boxPrice p (L+1)*(1+A+F)≤(n:ℝ)^16)
    (le:1/(n:ℝ)^2≤η/(16*p)) (sh:|s|≤1/(n:ℝ)^2):
    BandMode (shiftedMode w χ d₀ f s) 16:=by
  have lp:∀z,SampleLip (shiftedMode w χ d₀ f s z) ((n:ℝ)^16):=by
    intro z
    obtain ⟨b,m⟩:=shift_bounds dp chart hd cut cb cl an fc fl fn law le sh z
    refine ⟨?_,?_,?_⟩
    · intro x
      exact (b x).trans ((le_mul_of_one_le_right (le_trans (norm_nonneg _) (b x))
        (by linarith only [an,fn]:1≤1+A+F)).trans budget)
    · intro x hx
      have e:=nonlin_off cor kp dp ds sm hd cut large hx
      rw [shiftedMode,e,Complex.ofReal_zero,zero_mul,zero_mul]
    · intro x y
      exact (m x y).trans (mul_le_mul_of_nonneg_right budget (norm_nonneg _))
  refine ⟨shift_borel law.wc lp,?_,lp⟩
  intro z hz x
  rw [shiftedMode,law.cut z hz.le,mul_zero,zero_mul]

#print axioms shifted_band

end SelfNormalized.TwoRunBounds.Pop
end
