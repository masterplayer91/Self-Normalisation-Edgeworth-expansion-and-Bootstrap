import SelfNormalized.Section827SymmetryPolynomial
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open Filter
open scoped Topology
variable {m k k':ℕ} {H H':ℝ} {f g:RankPlane p→ℂ} {s:NumSpace p}

theorem same_layer (h:(fun t=>f (s,t)) =ᶠ[𝓝 0] (fun t=>g (s,t))) (x:Rows n p) (l:ℕ):
    sliceLayer f s x l=sliceLayer g s x l:=by
  have e:f (s,0)=g (s,0):=h.eq_of_nhds
  have d:=h.fderiv_eq (𝕜:=ℝ)
  have v:iteratedFDeriv ℝ 2 (fun t=>f (s,t)) 0=iteratedFDeriv ℝ 2 (fun t=>g (s,t)) 0:=by
    have w:(fun t=>f (s,t)) =ᶠ[𝓝[Set.univ] 0] (fun t=>g (s,t)):=by rwa [nhdsWithin_univ]
    rw [←iteratedFDerivWithin_univ,←iteratedFDerivWithin_univ]
    exact w.iteratedFDerivWithin_eq e _
  simp only [sliceLayer,sliceCorrection,slicePair,sliceFirst,sliceSecond,d,e,v]

theorem same_integral (hf:SmoothBand m k n H f) (hg:SmoothBand m k' n H' g)
    (h:∀s:NumSpace p,(fun t=>f (s,t)) =ᶠ[𝓝 0] (fun t=>g (s,t))) (x:Rows n p)
    (fi:Integrable (fun z=>scatterWeight m n f z*evenPolynomial 1 x z))
    (gi:Integrable (fun z=>scatterWeight m n g z*evenPolynomial 1 x z)):
    (∫z,scatterWeight m n f z*evenPolynomial 1 x z)=
    (∫z,scatterWeight m n g z*evenPolynomial 1 x z):=by
  have i:Integrable (fun z=>scatterWeight m n f z*evenPolynomial 1 x z) (volume.prod volume):=fi
  have j:Integrable (fun z=>scatterWeight m n g z*evenPolynomial 1 x z) (volume.prod volume):=gi
  change (∫z,scatterWeight m n f z*evenPolynomial 1 x z ∂(volume.prod volume))=
    (∫z,scatterWeight m n g z*evenPolynomial 1 x z ∂(volume.prod volume))
  rw [integral_prod _ i,integral_prod _ j]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs:‖s‖≤(n:ℝ)^m
  · have e:f (s,0)=g (s,0):=(h s).eq_of_nhds
    rw [(evenPolynomial_slice hf hs x).2,(evenPolynomial_slice hg hs x).2,
      same_layer (h s) x 1,same_layer (h s) x 2,e]
  simp [scatterWeight,hs]

#print axioms same_integral
end SelfNormalized.TwoRunBounds.Pop
end
