import SelfNormalized.Section827SymmetryOperators
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

variable {f:RankPlane p→ℂ} {s:NumSpace p}

theorem quartic_slice (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (x:Rows n p) (i:Fin n):
    SliceValue (fun t=>scatterWeight m n f (s,t)) (fun t=>jetQuartic 1 x (s,t) i)
      (f (s,0)*jetQuartic 1 x (s,0) i):=by
  refine ((slice_zero hf hs).scale _).congr ?_ rfl
  intro t
  simp [jetQuartic,evenSymbol,phaseS]

theorem cubic_affine (x:Rows n p) (i:Fin n) (s:NumSpace p) (t:ScatterSpace p):
    jetCubic x (s,t) i=jetCubic x (s,0) i +
      ↑(phaseT x (s,t) i) * -↑(phaseS x (s,0) i):=by
  have z:phaseT x (s,0) i=0:=by simp [phaseT]
  rw [jetCubic,jetCubic,z,show phaseS x (s,t) i=phaseS x (s,0) i from rfl]
  simp only [oddSymbol,Complex.ofReal_zero]
  ring

/-- Local polynomial correction for the unordered pair of distinct marked
rows. The coefficients follow the order of the two derivative directions. -/
def slicePair (f:RankPlane p→ℂ) (s:NumSpace p) (x:Rows n p) (i j:Fin n):ℂ:=
  f (s,0) * (jetCubic x (s,0) i * jetCubic x (s,0) j)
  + sliceFirst f s x i * (-↑(phaseS x (s,0) i) * jetCubic x (s,0) j)
  + sliceFirst f s x j * (jetCubic x (s,0) i * -↑(phaseS x (s,0) j))
  + sliceSecond f s x i j * (↑(phaseS x (s,0) i) * ↑(phaseS x (s,0) j))

theorem cubic_pair_slice (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (x:Rows n p) (i j:Fin n):
    SliceValue (fun t=>scatterWeight m n f (s,t))
      (fun t=>jetCubic x (s,t) i*jetCubic x (s,t) j) (slicePair f s x i j):=by
  unfold slicePair
  refine (((((slice_zero hf hs).scale _).add
    ((slice_first hf hs x i).scale _)).add
    ((slice_first hf hs x j).scale _)).add
    ((slice_second hf hs x i j).scale _)).congr ?_ rfl
  intro t
  dsimp only
  rw [cubic_affine x i s t,cubic_affine x j s t]
  ring

#print axioms cubic_pair_slice

end SelfNormalized.TwoRunBounds
end
