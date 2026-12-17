import SelfNormalized.Section828ShellTruncated
open Real MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 900000
variable {X:Type*} [MeasurableSpace X] {Q:Measure X} [IsProbabilityMeasure Q]
  {H b R:ℝ} {T W:X→ℝ} {G:Set X}

/-- A random band of thickness bW incurs only a logarithmic cost relative
to the scale 1/n². G need not be measurable. Thresholds beyond the final
dyadic shell are controlled by the full expectation of W. -/
theorem shell_bound {n:ℕ} [NeZero n]
    (hh:1≤H) (bn:0≤b) (wm:Measurable W) (wi:Integrable W Q) (wn:∀x,0≤W x)
    (_tm:Measurable T) (_tn:∀x,0≤T x)
    (small:Q.real {x|x∈G ∧ T x≤1/(n:ℝ)^2}≤H*(1/(n:ℝ)^2))
    (wide:∀r:ℝ,1/(n:ℝ)^2 ≤ r → r ≤ 2 →
      (∫x in {x|x∈G ∧ T x≤r},W x ∂Q)≤H*(1/(n:ℝ)^2)*r)
    (mean:(∫x,W x ∂Q)≤H*(1/(n:ℝ)^2)):
    Q.real {x|x∈G ∧ T x≤b*W x}≤8*(1+b)*H*(1+log (n:ℝ))*(1/(n:ℝ)^2):=by
  let R:=1/(n:ℝ)^2
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have rp:0<R:=by unfold R;positivity
  have hp:=zero_lt_one.trans_le hh
  have strip (r:ℝ) (hr:R≤r):(∫x in {x|x∈G ∧ T x≤r},W x ∂Q)≤H*R*r:=by
    rcases le_or_gt r 2 with h|h
    · exact wide r hr h
    exact (setIntegral_le_integral wi (ae_of_all _ wn)).trans
      (mean.trans (le_mul_of_one_le_right (mul_nonneg hp.le rp.le) (by linarith)))
  obtain ⟨k,hk,high⟩:=shell_count n
  have inner:=shell_truncated rp bn wm wi wn small strip k
  have tail:Q.real {x|1≤b*W x}≤b*(H*R):=by
    have mark:=mul_meas_ge_le_integral_of_nonneg (μ:=Q) (f:=fun x=>b*W x)
      (ae_of_all _ (fun x=>mul_nonneg bn (wn x))) (wi.const_mul b) 1
    rw [one_mul,integral_const_mul] at mark
    exact mark.trans (mul_le_mul_of_nonneg_left mean bn)
  have sub:{x|x∈G ∧ T x≤b*W x} ⊆
      {x|x∈G ∧ T x≤b*W x ∧ T x≤(2:ℝ)^k*R} ∪ {x|1≤b*W x}:=by
    intro x hx
    rcases le_total (T x) ((2:ℝ)^k*R) with t|t
    · exact Or.inl ⟨hx.1,hx.2,t⟩
    exact Or.inr (hk.trans (t.trans hx.2))
  have coeff:1+2*(k:ℝ)*b+b≤8*(1+b)*(1+log n):=by
    linarith only [log_natCast_nonneg n,bn,mul_le_mul_of_nonneg_right high bn]
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans
    ((add_le_add inner tail).trans ?_))
  change (1+2*(k:ℝ)*b)*H*R+b*(H*R)≤8*(1+b)*H*(1+log n)*R
  linarith only [mul_le_mul_of_nonneg_right coeff (mul_nonneg hp.le rp.le)]

#print axioms shell_bound

end SelfNormalized.TwoRunBounds.Pop
end
