import SelfNormalized.Section827SymmetryPolynomial
import SelfNormalized.Section827CombAdjust
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.WildWeights SelfNormalized.Cramer
variable {f:RankPlane p→ℂ} {s:NumSpace p} {K U:ℝ} {q:ℕ}

def sliceAdjustment (m:ℕ) (f:RankPlane p→ℂ) (x:Rows n p) (s:NumSpace p):ℂ:=
  if ‖s‖≤(n:ℝ)^m then sliceLayer f s x 1+sliceLayer f s x 2 else 0

theorem sliceAdjustment_eq (hf:SmoothBand m k n H f) (x:Rows n p) (s:NumSpace p):
    (∫ t,scatterWeight m n f (s,t)*
      (polynomialLayer 1 x (s,t) 1+polynomialLayer 1 x (s,t) 2))=sliceAdjustment m f x s:=by
  by_cases hs:‖s‖≤(n:ℝ)^m
  · rw [sliceAdjustment,if_pos hs]
    exact ((polynomial_slice hf hs x 1).add (polynomial_slice hf hs x 2)).2
  simp [scatterWeight,sliceAdjustment,hs]

/-- Remove the entire scatter-frequency integral from the extrapolated
adjustment. The remaining finite-band formula samples only the profile,
its gradient and its Hessian at zero scatter. -/
theorem jet_adjustment_slices [NeZero n] [NeZero p] {x:Rows n p}
    (kn:0≤K) (size:∑ i,normalizedSize x i^2≤K)
    (damp:PathDamping (rawFeature p 4) a x) (ap:0<a) (un:0≤U)
    (hf:SmoothBand m k n H f) (wt:spectralWeight volume a q n U (scatterWeight m n f)):
    Integrable (sliceAdjustment m f x) volume ∧
    jetAdjustment (scatterWeight m n f) 1 x=(∫s,sliceAdjustment m f x s).re:=by
  have h:Integrable (fun z=>scatterWeight m n f z*
      (polynomialLayer 1 x z 1+polynomialLayer 1 x z 2)) (volume.prod volume):=
    (jet_adjust kn size damp ap un wt (by norm_num:|(1:ℝ)|≤5)).1
  refine ⟨h.integral_prod_left.congr (Filter.Eventually.of_forall (sliceAdjustment_eq hf x)),?_⟩
  exact congrArg Complex.re ((integral_prod _ h).trans (integral_congr_ae
    (Filter.Eventually.of_forall (sliceAdjustment_eq hf x))))

#print axioms jet_adjustment_slices

end SelfNormalized.TwoRunBounds
end
