import SelfNormalized.Section826WeightBound
import SelfNormalized.Section826BoxCanonical
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

variable [NeZero p] {D J B T b v A η:ℝ}
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {x:Rows n p}
  {ν:ProbabilityMeasure ℝ}

/-- Width charts are only needed near the observed scatter. This
predicate no longer asks for any pointwise Fourier inequalities for
the discontinuous rank. -/
def BoxTerms (w:NumSpace p→ℂ) (k:ℕ) (H D B:ℝ) (x:Rows n p)
    (ν:ProbabilityMeasure ℝ) (b v:ℝ):Prop:=
  ∃(χ:ScatterSpace p→ℝ)(ψ:ScatterSpace p→NumSpace p),
    (∀t,χ t∈Icc (0:ℝ) 1) ∧
    (∀t,(∀j l,|t (quadraticSlot j l)|<D) → χ t=1 ∧ ψ t=exactWidth x b t) ∧
    let f:=boxProfile w χ (inset n ψ)
    let g:=boxProfile w χ (outset n ψ)
    SmoothBand 4 k n H f ∧ SmoothBand 4 k n H g ∧
    v-B*sixthWidth x≤prediction volume (scatterWeight 4 n f) ν x ∧
    prediction volume (scatterWeight 4 n g) ν x≤v+B*sixthWidth x

theorem box_to_profile (q:KernelLaw n T w K) (tn:0≤T)
    (terms:BoxTerms w k H D B x ν b v):
    ApproxProfileBrackets 4 k H D 1 B T x ν b v:=by
  obtain ⟨χ,ψ,clip,hit,fi,gi,l,u⟩:=terms
  refine ⟨_,_,fi,gi,l,u,?_,?_⟩
  · intro z small
    obtain ⟨e,t⟩:=hit z.2 small
    exact box_squeeze q tn (exact_gap x b z ψ t) e
  intro z _
  exact ⟨(trial_unit q clip _ _).2,le_add_of_nonneg_left (trial_unit q clip _ _).1⟩

def BoxFit (w:NumSpace p→ℂ) (k:ℕ) (H D A B:ℝ) (x:Rows n p) (η a:ℝ) (h₀ h₁:ℝ→ℝ):Prop:=
  ∀(ν:ProbabilityMeasure ℝ)(r:ℝ),runPair ν r →
    let h:=fun t=>h₀ t+r*h₁ t
    |h a|≤A*tensorScale x ∧
    (∀b∈Icc (η/2) (1-η/2),|h b-h a|≤A*tensorScale x*|b-a|) ∧
    ∀b∈Icc (η/2) (1-η/2),BoxTerms w k H D B x ν b (b+h b)

theorem fit_to_profile (q:KernelLaw n T w K) (tn:0≤T) {h₀ h₁:ℝ→ℝ}
    (terms:BoxFit w k H D A B x η a h₀ h₁):
    ApproxProfileFit 4 k H D 1 A B T x η a h₀ h₁:=by
  intro ν r law
  obtain ⟨s,l,j⟩:=terms ν r law
  exact ⟨s,l,fun b hb=>box_to_profile q tn (j b hb)⟩

#print axioms box_to_profile

end SelfNormalized.TwoRunBounds
end
