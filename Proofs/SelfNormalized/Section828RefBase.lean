import SelfNormalized.Section828Bridge
import SelfNormalized.Section827PopMixUniform
import SelfNormalized.Section828Global
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows correl)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}
variable [NeZero p] {T D C H B η V:ℝ}
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p}

open SelfNormalized.CubeDensityChart
variable [NeZero n] {κ:ℝ} {x:Rows n p}


theorem gaussValue_sub (hn:0≤H)
    (hs:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ s)))
    (ht:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ t))) (x:Rows n p):
    gaussValue w χ d₀ s x-gaussValue w χ d₀ t x =
      (∫z,(anchored w χ d₀ s z-anchored w χ d₀ t z)*gaussOsc z x).re:=by
  obtain ⟨_,_,us⟩:=anchored_weight zero_lt_one hn hs
  obtain ⟨_,_,ut⟩:=anchored_weight zero_lt_one hn ht
  unfold gaussValue
  rw [←Complex.sub_re,←integral_sub (gauss_integrable us x) (gauss_integrable ut x)]
  simp only [sub_mul]

theorem ref_bound (cor:Correlation (correl P) κ U) (kp:0<κ)
    (dn:0≤D) (sm:(p:ℝ)*D≤κ/2)
    (near:‖scatterEntry (normalizedRows x)-correl P‖≤D)
    {g:RankPlane p→ℂ} (vn:0≤V) (wt:spectralWeight volume (κ/4) m n V g):
    |(∫z,g z*gaussOsc z x).re|≤V*(expCost (κ/4) m+1):=by
  have bd(z:RankPlane p):‖gaussOsc z x‖ ≤ 1*freqAmp z^12 *
      exp (-(κ/4)*min (n:ℝ) (firstEnergy z)):=by
    rw [gaussOsc,norm_mul,scatterPhase_sum,Complex.norm_exp_ofReal_mul_I,one_mul,one_mul]
    exact (gauss_decay cor kp dn sm near z).trans
      (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (freqAmp_ge z)))
  have h:=eval_meas (f:=gaussOsc) (gaussOsc_cont n p).measurable x
  have g:=(comb_integral (by positivity) vn zero_le_one wt h bd).2
  rw [one_mul] at g
  exact (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans g)

/-- All-sample control of motion of the localized Gaussian reference.
On the complement of the chart the shifted cutoff kills both integrals. -/
theorem uniform_ref (P:RowLaw p) (cor:Correlation (correl P) κ U)
    (kp:0<κ) (dp:0<D) (_ds:4*D≤1/2) (small:36*(p:ℝ)*(4*D)≤κ/2)
    (hn:0≤H) (ep:0<η) (vp:0<V):
    ∃J:ℝ,0<J ∧ ∀n:ℕ,∀[NeZero n],∀(d₀ x:Rows n p) (w:NumSpace p→ℂ)(χ:ScatterSpace p→ℝ),
      d₀∉badScatter P n D → (∀v,2*D<‖v‖ → χ v=0) → JetLip w χ η (κ/4) V d₀ →
      (∀a∈Icc η (1-η),SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a))) →
      ∀s∈Icc η (1-η),∀t∈Icc η (1-η),
      |gaussValue w χ d₀ s x-gaussValue w χ d₀ t x|≤J*|s-t|:=by
  have cp:0<κ/4:=by positivity
  have ec:=expCost_pos cp (planeDegree p)
  refine ⟨V*(expCost (κ/4) (planeDegree p)+1),by positivity,?_⟩
  intro n _ d₀ x w χ hd cut lip smooth s hs t ht
  rcases le_or_gt ‖shift d₀ x‖ (2*D) with e|e
  · have near:=near_shift dp hd e
    have sm:(p:ℝ)*(4*D)≤κ/2:=by
      linarith only [small,show 0≤(p:ℝ)*D by positivity]
    rw [gaussValue_sub hn (smooth s hs) (smooth t ht)]
    exact (ref_bound cor kp (by positivity) sm near (by positivity)
      (anchor_diff ep lip hs ht)).trans_eq (by ring)
  rw [gaussValue_vanish hn cut (smooth s hs) e,gaussValue_vanish hn cut (smooth t ht) e,
    sub_zero,abs_zero]
  positivity

#print axioms uniform_ref

end SelfNormalized.TwoRunBounds.Pop
end
