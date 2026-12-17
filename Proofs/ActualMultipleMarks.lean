import MarkedSampleDeletion
noncomputable section
namespace SelfNormalized.ActualMultipleMarks
open Finset Real MeasureTheory PositiveScalar DeletedGaussianTail MarkedSampleDeletion
open scoped BigOperators

/-- The summed contribution from two or more marks on a moving upper tail.
The mark values may depend on the unmarked coordinates. -/
theorem binomial_tail (n:ℕ) {x r:ℝ} (x1:1≤x) (r0:0≤r) (r1:r≤1)
    (small:n*r*exp 1≤1/2) (size: 6 + 16*shapeConstant + 200*shapeConstant*(1+x^4)+x^2 ≤ n)
    {Ω:ℕ→Type*} [∀k,MeasurableSpace (Ω k)] (μ:∀k,Measure (Ω k)) [∀k,IsProbabilityMeasure (μ k)]
    (g:∀k,Ω k→Fin (n-k)→ℝ) (z:∀k,Ω k→Fin k→ℝ)
    (hg:∀k,MeasurePreserving (g k) (μ k) (iidNormal (n-k))) :
    let f:=fun k=> (μ k).real {ω|x<Deletion.root (Sum.elim (g k ω) (z k ω))}
    ∑ j ∈ range (n-1), (n.choose (j+2):ℝ)*r^(j+2)*(1-r)^(n-(j+2))*f (j+2)
    ≤ 2*MarkedSampleDeletion.constant * Q x *((n:ℝ)*r*exp 1)^2 := by
  intro f
  have c:0≤shapeConstant:=by unfold shapeConstant;positivity
  have C:0≤MarkedSampleDeletion.constant:=le_trans (by norm_num : (0:ℝ)≤2) (le_max_left ..)
  apply MultipleMarkBound.weighted_remainder n r (exp 1) MarkedSampleDeletion.constant (Q x)
    r0 r1 C (CriticalProducts.gaussian_survival_pos x).le (exp_pos _).le small f (fun _=>ENNReal.toReal_nonneg)
  intro k _ kn
  apply arbitrary_marks (μ k) (g k) (z k) (hg k) x1
  intro few
  rw [Nat.cast_sub kn]
  have b:0≤200*shapeConstant*(1+x^4):=by positivity
  exact ⟨by linarith,by linarith,by linarith⟩
end SelfNormalized.ActualMultipleMarks
#print axioms SelfNormalized.ActualMultipleMarks.binomial_tail
