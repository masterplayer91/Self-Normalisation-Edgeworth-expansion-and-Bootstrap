import PairedRectangleBound
namespace SelfNormalized.UpperTailAtExtreme
open MeasureTheory ProbabilityTheory Set Real CountedSampling CountedGaussianTail CountedTailExpansion
open PositiveScalar Student DeletedGaussianTail
noncomputable section
theorem zero (n:ℕ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (x:ℝ):
 fixed n 0 ν x=(iidNormal n).real {g|x<selfRoot g}:=by
 have h:=fixed_mask (∅:Finset (Fin n)) (gaussianReal 0 1) ν x
 simpa [fixed,Finset.card_empty,coordinate,tail,iidNormal,measureReal_def,Deletion.root,selfRoot,total,sumsq] using congrArg ENNReal.toReal h.symm

theorem upper (n:ℕ) (hn:1≤n) (ν:Measure ℝ) [IsProbabilityMeasure ν] {r x:ℝ} (r0:0≤r) (r1:r≤1)
 (x1:1≤x) (small:n*r*exp 1≤1/2) (size:6+16*shapeConstant+200*shapeConstant*(1+x^4)+x^2≤n) :
 mixed n ν ⟨1-r,sub_nonneg.mpr r1⟩ ⟨r,r0⟩ x ≤
 (iidNormal n).real {g|x<selfRoot g} + (n:ℝ)*r*fixed n 1 ν x +
 2*MarkedSampleDeletion.constant*Q x*((n:ℝ)*r*exp 1)^2 := by
 rw [expansion n hn,zero]
 have bound:=multiple n ν x1 r0 r1 small size
 have powle (j:ℕ):(1-r)^j≤1:=pow_le_one₀ (sub_nonneg.mpr r1) (by linarith)
 have a:=mul_le_mul_of_nonneg_right (powle n) (show 0≤(iidNormal n).real {g|x<selfRoot g} from ENNReal.toReal_nonneg)
 have b:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (powle (n-1)) (show 0≤n*r by positivity))
   (show 0≤fixed n 1 ν x from ENNReal.toReal_nonneg)
 simp only [one_mul,mul_one] at a b
 apply add_le_add (add_le_add a b) bound
end
end SelfNormalized.UpperTailAtExtreme
#print axioms SelfNormalized.UpperTailAtExtreme.upper
