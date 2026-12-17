import SelfNormalized.Section827SymmetryDiagonal
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

variable {f:RankPlane p→ℂ} {s:NumSpace p}

/-- Normalized fourth moment and square of the third moment. This formula
uses the same contracted tensors for population and empirical inputs. -/
def tensorSlice (u:ScatterSpace p→ℂ) (b c r:ℝ) (d:ScatterSpace p):ℂ:=
  ((-(r:ℂ)/12-(c:ℂ)^2/72)*u 0+
    (c:ℂ)/6*fderiv ℝ u 0 d-
    iteratedFDeriv ℝ 2 u 0 ![d,d]/2)*↑(exp (-b/2))

def tensorSymbol (s:NumSpace p) (x:Rows n p) (t:ScatterSpace p):ℂ:=
  (-(samplePower s x 4:ℂ)/12-(samplePower s x 3:ℂ)^2/72+
    ↑(∑j,t j*sampleDirection s x j)*Complex.I*↑(samplePower s x 3)/6+
    (↑(∑j,t j*sampleDirection s x j):ℂ)^2/2)*
    ↑(exp (-samplePower s x 2/2))/(n:ℂ)

theorem jet_full_normalized (s:NumSpace p) (x:Rows n p) (t:ScatterSpace p):
    jetFull x (s,t)=tensorSymbol s x t:=by
  have nn:0≤samplePower s x 2:=by unfold samplePower;positivity
  have q:(↑(√(n:ℝ)):ℂ)^2=(n:ℂ):=by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg n),Complex.ofReal_natCast]
  rw [jet_full_identity,sample_quartic,sample_cubic,sample_second,rowNormal,Real.sq_sqrt nn,
    div_pow,q,tensorSymbol,sub_sq]
  simp only [div_pow,mul_pow,Complex.I_sq]
  ring

theorem tensor_symbol_slice (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (x:Rows n p):
    SliceValue (fun t=>scatterWeight m n f (s,t)) (fun t=>jetFull x (s,t))
      (tensorSlice (fun y=>f (s,y)) (samplePower s x 2) (samplePower s x 3)
        (samplePower s x 4) (sampleDirection s x)/(n:ℂ)):=by
  let d:=sampleDirection s x
  let a:ℂ:= -(samplePower s x 4:ℂ)/12-(samplePower s x 3:ℂ)^2/72
  let b:ℂ:=Complex.I*↑(samplePower s x 3)/6
  let c:ℂ:=↑(exp (-samplePower s x 2/2))/(n:ℂ)
  let L:=fun t:ScatterSpace p=>(↑(∑j,t j*d j):ℂ)
  have u:SliceValue (fun t=>scatterWeight m n f (s,t)) L
      (fderiv ℝ (fun y=>f (s,y)) 0 d/Complex.I):=
    ⟨scatter_integrable_one hf hs d,scatter_moment_one hf hs d⟩
  have v:SliceValue (fun t=>scatterWeight m n f (s,t)) (fun t=>L t*L t)
      (iteratedFDeriv ℝ 2 (fun y=>f (s,y)) 0 ![d,d]/Complex.I^2):=by
    simp only [SliceValue,L,←mul_assoc]
    exact ⟨scatter_integrable_two hf hs d d,scatter_moment_two hf hs d d⟩
  refine (((((slice_zero hf hs).scale a).add (u.scale b)).add (v.scale (1/2))).scale c).congr ?_ ?_
  · intro t
    rw [jet_full_normalized]
    dsimp only [tensorSymbol,L,a,b,c,d]
    ring
  dsimp only [tensorSlice,a,b,c,d]
  rw [Complex.I_sq]
  field_simp [Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

#print axioms tensor_symbol_slice

end SelfNormalized.TwoRunBounds
end
