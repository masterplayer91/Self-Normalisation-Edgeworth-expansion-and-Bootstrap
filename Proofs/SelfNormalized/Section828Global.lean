import SelfNormalized.Section828GaussMark
import SelfNormalized.Section827PopMixUniform
import SelfNormalized.Section828GlobalBase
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


omit [NeZero p] [NeZero n] in
theorem globalMark_meas (mm:Measurable (anchored w χ d₀ a)) :
    Measurable (globalMark w χ d₀ a) := by
  have m:Measurable (fun y:Rows n p × RankPlane p=>anchored w χ d₀ a y.2 * markJet y.2 y.1):=
    (mm.comp measurable_snd).mul (markJet_cont n p).measurable
  have mi:Measurable (fun x:Rows n p=>∫z,anchored w χ d₀ a z * markJet z x):=
    m.stronglyMeasurable.integral_prod_right'.measurable
  exact Complex.continuous_re.measurable.comp mi

theorem globalMark_sub (hn:0≤H)
    (ha:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (hs:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ s))) (x:Rows n p):
    globalMark w χ d₀ a x-globalMark w χ d₀ s x =
      (∫z,(anchored w χ d₀ a z-anchored w χ d₀ s z)*markJet z x).re:=by
  unfold globalMark
  rw [←Complex.sub_re,←integral_sub (anchored_mark_int hn ha x) (anchored_mark_int hn hs x)]
  simp only [sub_mul]

#print axioms globalMark_meas
#print axioms globalMark_sub
/-- Away from the localization region both the full Fourier test and the
Gaussian term vanish, hence the marked part has no exterior contribution. -/
theorem globalMark_vanish (hn:0≤H) (cut:∀v,D<‖v‖ → χ v=0)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (far:D<‖shift d₀ x‖):globalMark w χ d₀ a x=0:=by
  rw [globalMark,anchored_mark hn hf x,commonBias,sub_add_cancel,gaussValue_vanish hn cut hf far,sub_zero]
  unfold recoveredIntegral
  rw [jet_vanish cut hf far,Complex.zero_re]

#print axioms globalMark_vanish
/-- Uniform boundedness and Lipschitz dependence on the rank level for
the marked correction. Localization eliminates all restrictions on x.
The spectral control and smoothness assumptions only concern d₀. -/
theorem uniform_global (P:RowLaw p) (cor:Correlation (correl P) κ U)
    (kp:0<κ) (dp:0<D) (ds:4*D≤1/2) (small:36*(p:ℝ)*(4*D)≤κ/2)
    (hn:0≤H) (ep:0<η) (vp:0<V):
    ∃J:ℝ,0<J ∧ ∀n:ℕ,∀[NeZero n],∀(d₀ x:Rows n p) (w:NumSpace p→ℂ)(χ:ScatterSpace p→ℝ),
      d₀∉badScatter P n D → (∀v,2*D<‖v‖ → χ v=0) → JetLip w χ η (κ/4) V d₀ →
      (∀a∈Icc η (1-η),SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a))) →
      ∀a∈Icc η (1-η), |globalMark w χ d₀ a x|≤J ∧
      ∀s∈Icc η (1-η), |globalMark w χ d₀ a x-globalMark w χ d₀ s x|≤J*|a-s|:=by
  have cp:0<κ/4:=by positivity
  let m:=4*firstOrder p (scatterOrder p+1)
  let J:=(uniformCost p+1)*(V*(expCost (κ/4) m+1))
  have jp:0<J:=by
    have ec:=expCost_pos cp m
    have uc:=uniformCost_pos p
    unfold J;positivity
  refine ⟨J,jp,?_⟩
  intro n _ d₀ x w χ hd cut lip smooth a ha
  rcases le_or_gt ‖shift d₀ x‖ (2*D) with e|e
  · have near:=near_shift dp hd e
    have sm:(p:ℝ)*(4*D)≤κ/2:=by
      linarith only [small,show 0≤(p:ℝ)*D by positivity]
    have dn:0≤4*D:=by positivity
    have du:4*D≤1:=by linarith
    have qa:=jet_in_area ep ha (p:=p)
    refine ⟨globalMark_bound cor kp dn du sm near vp.le
      (translation (center d₀) (lip.1 _ qa)),?_⟩
    intro s hs
    have wt:=translation (center d₀) (lip.2 _ qa _ (jet_in_area ep hs))
    have eq:‖(a,(0:ℝ))-(s,(0:ℝ))‖=|a-s|:=by simp [Prod.norm_def]
    rw [eq] at wt
    have diff:spectralWeight volume (κ/4) m n (V*|a-s|)
        (fun z=>anchored w χ d₀ a z-anchored w χ d₀ s z):=by
      simp only [anchored,translate,←sub_mul]
      exact wt
    rw [globalMark_sub hn (smooth a ha) (smooth s hs)]
    exact (globalMark_bound cor kp dn du sm near (by positivity) diff).trans_eq
      (by unfold J;ring)
  have zero:=fun t ht=>globalMark_vanish hn cut (smooth t ht) e
  rw [zero a ha,abs_zero]
  refine ⟨jp.le,?_⟩
  intro s hs
  rw [zero s hs,sub_zero,abs_zero]
  positivity

#print axioms uniform_global

end SelfNormalized.TwoRunBounds.Pop
end
