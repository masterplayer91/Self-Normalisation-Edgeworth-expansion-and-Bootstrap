import SelfNormalized.Section828GaussEnvelope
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

variable [NeZero n]

theorem anchored_weight (ap:0<c) (hn:0≤H)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a))):
    ∃V:ℝ,0<V ∧ spectralWeight volume c (4*firstOrder p (scatterOrder p)) n V (anchored w χ d₀ a):=by
  obtain ⟨V,vp,wt⟩:=spectral_of_smoothBand p ap hn 4 (scatterOrder p)
  refine ⟨V,vp,?_⟩
  simp only [anchored,jetBand,add_zero]
  exact translation (center d₀) (wt n _ hf)


variable [NeZero p]

theorem anchored_mark_int (hn:0≤H)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a))) (x:Rows n p):
    Integrable (fun z=>anchored w χ d₀ a z * markJet z x):=by
  obtain ⟨_,_,wt⟩:=anchored_weight zero_lt_one hn hf
  exact mark_integrable wt x

theorem mark_separate {g:RankPlane p→ℂ}
    (wt:spectralWeight volume c m n U g) (x:Rows n p):
    (recoveredIntegral g x).re=(∫z,g z*markJet z x).re+(∫z,g z*gaussOsc z x).re:=by
  have eq:(fun z=>g z * (scatterPhase z x*evenPolynomial 1 x z))=
      (fun z=>g z * markJet z x + g z * gaussOsc z x):=by
    funext z;rw [markJet,gaussOsc,evenPolynomial,add_assoc,←mul_add,←mul_add,add_comm (gaussCF x z)]
  rw [recoveredIntegral,eq,integral_add (mark_integrable wt x) (gauss_integrable wt x),Complex.add_re]

theorem anchored_mark (hn:0≤H)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a))) (x:Rows n p):
    (∫z,anchored w χ d₀ a z * markJet z x).re=commonBias w χ d₀ a x+a-gaussValue w χ d₀ a x:=by
  obtain ⟨_,_,wt⟩:=anchored_weight zero_lt_one hn hf
  rw [show commonBias w χ d₀ a x=(recoveredIntegral (anchored w χ d₀ a) x).re-a from rfl,
    sub_add_cancel,mark_separate wt x,gaussValue,add_sub_cancel_right]

#print axioms anchored_mark_int
#print axioms anchored_mark
end SelfNormalized.TwoRunBounds.Pop
end
