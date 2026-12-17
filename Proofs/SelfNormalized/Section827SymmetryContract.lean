import SelfNormalized.Section827SymmetryCanonical
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Cramer SelfNormalized.WildWeights
variable {x:Rows n p} {U K:ℝ} {f:RankPlane p→ℂ} {q:ℕ}

def tensorBand (m:ℕ) (f:RankPlane p→ℂ) (x:Rows n p) (s:NumSpace p):ℂ:=
  if ‖s‖≤(n:ℝ)^m then tensorSlice (fun y=>f (s,y)) (samplePower s x 2) (samplePower s x 3)
        (samplePower s x 4) (sampleDirection s x) else 0

theorem tensor_band_eq (hf:SmoothBand m k n H f) (x:Rows n p) (s:NumSpace p):
    (∫t,scatterWeight m n f (s,t)*jetFull x (s,t))=tensorBand m f x s/(n:ℂ):=by
  by_cases hs:‖s‖≤(n:ℝ)^m
  · rw [tensorBand,if_pos hs]
    exact (tensor_symbol_slice hf hs x).2
  simp [scatterWeight,tensorBand,hs]

/-- The leading coefficient in the two-run extrapolation is evaluated on
the sample second, third and fourth tensors. The replacement of distinct
rows by a tensor square costs at most a sixth-width term. -/
theorem jet_tensor_bound [NeZero n] [NeZero p] (kn:0≤K)
    (size:∑ i,normalizedSize x i^2≤K)
    (damp:PathDamping (rawFeature p 4) a x) (ap:0<a) (un:0≤U)
    (hf:SmoothBand m k n H f) (wt:spectralWeight volume a q n U (scatterWeight m n f)):
    Integrable (tensorBand m f x) volume ∧
    |jetAdjustment (scatterWeight m n f) 1 x-(∫s,tensorBand m f x s).re/(n:ℝ)|≤
      128*sixthWidth x*(U*(expCost a q+1)):=by
  let g:=scatterWeight m n f
  let F:=fun z=>g z*(polynomialLayer 1 x z 1+polynomialLayer 1 x z 2)
  let G:=fun z=>g z*jetDiagonal x z
  have fi:Integrable F volume:=(jet_adjust kn size damp ap un wt (by norm_num:|(1:ℝ)|≤5)).1
  obtain ⟨gi,gb⟩:=jet_diag_integral damp ap un wt
  have e:(fun z=>g z*jetFull x z)=F+G:=by
    funext z
    exact mul_add _ _ _
  have i:Integrable (fun z=>g z*jetFull x z) (volume.prod volume):=by
    rw [e]
    exact fi.add gi
  have u:Integrable (fun s=>tensorBand m f x s/(n:ℂ)) volume:=
    i.integral_prod_left.congr (Filter.Eventually.of_forall (tensor_band_eq hf x))
  have nn:(n:ℂ)≠0:=by exact_mod_cast NeZero.ne n
  refine ⟨(u.mul_const (n:ℂ)).congr (Filter.Eventually.of_forall fun s=>div_mul_cancel₀ _ nn),?_⟩
  have eq:(∫z,F z)+(∫z,G z)=(∫s,tensorBand m f x s)/(n:ℂ):=by
    rw [←integral_add fi (show Integrable G volume from gi),←integral_div]
    have h:=(integral_prod _ i).trans (integral_congr_ae
      (Filter.Eventually.of_forall (tensor_band_eq hf x)))
    rw [e] at h
    exact h
  have re:=congrArg Complex.re eq
  rw [Complex.add_re,←Complex.ofReal_natCast,Complex.div_ofReal_re] at re
  change |(∫z,F z).re-_|≤_
  rw [←re,sub_add_cancel_left,abs_neg]
  exact (Complex.abs_re_le_norm _).trans gb

#print axioms jet_tensor_bound

end SelfNormalized.TwoRunBounds
end
