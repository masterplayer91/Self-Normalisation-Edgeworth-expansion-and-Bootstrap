import SelfNormalized.Section827SymmetryAction
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

variable {f:RankPlane p→ℂ} {s:NumSpace p}

def jetDir (x:Rows n p) (i:Fin n):ScatterSpace p:=fun j=>rawFeature p 4 j (x i)/(n:ℝ)

theorem jetDir_sum (x:Rows n p) (i:Fin n) (s:NumSpace p) (t:ScatterSpace p):
    (∑j,t j*jetDir x i j)=phaseT x (s,t) i:=by
  simp only [phaseT,jetDir,←mul_div_assoc,Finset.sum_div]

def sliceFirst (f:RankPlane p→ℂ) (s:NumSpace p) (x:Rows n p) (i:Fin n):ℂ:=
  fderiv ℝ (fun y=>f (s,y)) 0 (jetDir x i)/Complex.I

def sliceSecond (f:RankPlane p→ℂ) (s:NumSpace p) (x:Rows n p) (i j:Fin n):ℂ:=
  iteratedFDeriv ℝ 2 (fun y=>f (s,y)) 0 ![jetDir x i,jetDir x j]/Complex.I^2

theorem slice_zero (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m):
    SliceValue (fun t=>scatterWeight m n f (s,t)) (fun _=>1) (f (s,0)):=by
  simp only [SliceValue,mul_one]
  exact ⟨scatter_integrable_zero hf hs,scatter_moment_zero hf hs⟩

theorem slice_first (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (x:Rows n p) (i:Fin n):
    SliceValue (fun t=>scatterWeight m n f (s,t)) (fun t=>↑(phaseT x (s,t) i))
      (sliceFirst f s x i):=by
  simp only [SliceValue,sliceFirst,←jetDir_sum]
  exact ⟨scatter_integrable_one hf hs _,scatter_moment_one hf hs _⟩

theorem slice_second (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (x:Rows n p) (i j:Fin n):
    SliceValue (fun t=>scatterWeight m n f (s,t))
      (fun t=>↑(phaseT x (s,t) i)*↑(phaseT x (s,t) j)) (sliceSecond f s x i j):=by
  simp only [SliceValue,sliceSecond,←jetDir_sum,←mul_assoc]
  exact ⟨scatter_integrable_two hf hs _ _,scatter_moment_two hf hs _ _⟩


end SelfNormalized.TwoRunBounds
end
