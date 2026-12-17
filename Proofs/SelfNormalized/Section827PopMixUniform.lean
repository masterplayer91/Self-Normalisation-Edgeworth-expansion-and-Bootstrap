import SelfNormalized.Section827PopMixBound
import SelfNormalized.Section827PopMixVanish
import SelfNormalized.Section827PopMixRecovery
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open SelfNormalized.Specification (correl)
open SelfNormalized.CubeDensityChart
variable [NeZero p] {D κ H:ℝ}

theorem near_shift (dp:0<D) {d₀ x:Rows n p} (hd:d₀∉badScatter P n D)
    (low:‖shift d₀ x‖≤2*D):
    ‖scatterEntry (normalizedRows x)-correl P‖≤4*D:=by
  have e:‖scatterEntry (normalizedRows x)-scatterEntry (normalizedRows d₀)‖≤2*D:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have s:=(norm_le_pi_norm (shift d₀ x) (quadraticSlot i j)).trans low
    simp only [shift,Pi.sub_apply,point_scatter] at s
    exact s
  have d:‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3:=not_not.mp hd
  exact (norm_sub_le_norm_sub_add_norm_sub _ (scatterEntry (normalizedRows d₀)) _).trans
    ((add_le_add e d).trans (by linarith))

/-- A uniform constant even on the exceptional designs. The cutoff kills
the exterior integral identically. On the remaining designs its support
already forces a positive Gaussian spectral gap and a bounded trace. -/
theorem uniform_transferred (P:RowLaw p) (cor:Correlation (correl P) κ U)
    (kp:0<κ) (dp:0<D) (ds:4*D≤1/2) (small:36*(p:ℝ)*(4*D)≤κ/2) (hn:0≤H):
    ∃J:ℝ,0<J ∧ ∀n:ℕ,∀[NeZero n],∀(d₀ x:Rows n p) (w:NumSpace p→ℂ)
      (χ:ScatterSpace p→ℝ) (a:ℝ), d₀∉badScatter P n D →
      (∀v,2*D<‖v‖ → χ v=0) →
      SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)) →
      |(∫z,translate (center d₀) (jetBand w χ d₀ (a,0)) z*
        (scatterPhase z x*evenPolynomial 1 x z)).re|≤J:=by
  have ap:0<κ/4:=by positivity
  obtain ⟨V,vp,wt⟩:=spectral_of_smoothBand p ap hn 4 (scatterOrder p)
  have bp:=uniformCost_pos p
  have h:=expCost_pos ap (4*firstOrder p (scatterOrder p))
  let J:=uniformCost p * (V*(expCost (κ/4) (4*firstOrder p (scatterOrder p))+1))
  have jp:0<J:=by unfold J;positivity
  refine ⟨J,jp,?_⟩
  intro n _ d₀ x w χ a hd cut hf
  rcases le_or_gt ‖shift d₀ x‖ (2*D) with e|e
  · have near:=near_shift dp hd e
    have sm:(p:ℝ)*(4*D)≤κ/2:=by
      linarith only [small,show 0≤(p:ℝ)*D by positivity]
    have q:=(comb_integral ap vp.le bp.le
      (wt n _ (shift_smooth hf (shift d₀ x))) (evenPolynomial_cont 1 x).measurable
      (uniform_point cor kp (by positivity) (by linarith) sm near)).2
    simp only [jetBand,add_zero,scatter_product,←shift_weight]
    exact (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans q)
  rw [jet_vanish cut hf e,Complex.zero_re,abs_zero];exact jp.le

#print axioms uniform_transferred
end SelfNormalized.TwoRunBounds.Pop
end
