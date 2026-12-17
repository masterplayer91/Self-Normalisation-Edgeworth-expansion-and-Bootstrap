import SelfNormalized.Section827SymmetryDual
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open scoped ContDiff FourierTransform
open VectorFourier
variable {f:RankPlane p→ℂ} {s:NumSpace p}

theorem scatter_moment_zero (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m):
    (∫ t,scatterWeight m n f (s,t))=f (s,0):=by
  simpa using scatter_moment hf hs (j:=0) (by decide) 0

theorem scatter_moment_one (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (d:ScatterSpace p):
    (∫ t,scatterWeight m n f (s,t) * ↑(∑ j,t j*d j))=
    fderiv ℝ (fun y=>f (s,y)) 0 d/Complex.I:=by
  simpa [Fin.prod_univ_one] using scatter_moment hf hs (j:=1) (by decide) ![d]

theorem scatter_integrable_one (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (d:ScatterSpace p):
    Integrable (fun t=>scatterWeight m n f (s,t) * ↑(∑ j,t j*d j)) volume:=by
  simpa [Fin.prod_univ_one] using scatter_integrable hf hs (j:=1) (by decide) ![d]

theorem scatter_moment_two (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (d e:ScatterSpace p):
    (∫ t,scatterWeight m n f (s,t) * ↑(∑ j,t j*d j) * ↑(∑ j,t j*e j))=
    iteratedFDeriv ℝ 2 (fun y=>f (s,y)) 0 ![d,e]/Complex.I^2:=by
  simpa [Fin.prod_univ_two,mul_assoc] using scatter_moment hf hs (j:=2) (by decide) ![d,e]

theorem scatter_integrable_two (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (d e:ScatterSpace p):
    Integrable (fun t=>scatterWeight m n f (s,t) * ↑(∑ j,t j*d j) * ↑(∑ j,t j*e j)) volume:=by
  simpa [Fin.prod_univ_two,mul_assoc] using scatter_integrable hf hs (j:=2) (by decide) ![d,e]

#print axioms scatter_moment_one
#print axioms scatter_moment_two

end SelfNormalized.TwoRunBounds
end
