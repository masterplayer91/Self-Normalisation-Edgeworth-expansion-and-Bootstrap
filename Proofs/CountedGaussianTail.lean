import CountedSampling
namespace SelfNormalized.CountedGaussianTail
open MeasureTheory ProbabilityTheory Real Finset CountedSampling DeletedGaussianTail PositiveScalar
open scoped ENNReal NNReal
noncomputable section
instance (n k:ℕ) (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i:Fin (n-k) ⊕ Fin k):
    IsProbabilityMeasure (blocks μ ν n k i) := by cases i <;> assumption

abbrev experiment (n k:ℕ) (ν:Measure ℝ) := (iidNormal (n-k)).prod (Measure.pi (fun _:Fin k=>ν))

theorem blocks_eq (n k:ℕ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (x:ℝ) :
   (tail (blocks (gaussianReal 0 1) ν n k) x).toReal =
   (experiment n k ν).real {ω | x<Deletion.root (Sum.elim ω.1 ω.2)} := by
   have h:=measurePreserving_sumPiEquivProdPi_symm (blocks (gaussianReal 0 1) ν n k)
   have ms:Measurable (@Deletion.root (Fin (n-k) ⊕ Fin k) _):=by unfold Deletion.root;fun_prop
   have eq:=h.measure_preimage (s:={y| x<Deletion.root y}) (measurableSet_lt measurable_const ms).nullMeasurableSet
   exact congrArg ENNReal.toReal eq.symm

theorem multiple (n:ℕ) (ν:Measure ℝ) [IsProbabilityMeasure ν] {x r:ℝ} (x1:1≤x) (r0:0≤r) (r1:r≤1)
 (small:n*r*exp 1≤1/2) (size: 6+16*shapeConstant+200*shapeConstant*(1+x^4)+x^2≤n) :
 ∑ j∈range (n-1),(n.choose (j+2):ℝ)*r^(j+2)*(1-r)^(n-(j+2))*
   (tail (blocks (gaussianReal 0 1) ν n (j+2)) x).toReal ≤
   2*MarkedSampleDeletion.constant*Q x*((n:ℝ)*r*exp 1)^2 := by
 letI (k:ℕ) : IsProbabilityMeasure (experiment n k ν) := by apply Measure.prod.instIsProbabilityMeasure
 simp_rw [blocks_eq]
 apply ActualMultipleMarks.binomial_tail n x1 r0 r1 small size (fun k=>experiment n k ν)
    (fun _=>Prod.fst) (fun _=>Prod.snd)
 intro k
 exact ⟨measurable_fst,by simp [experiment]⟩

end
end SelfNormalized.CountedGaussianTail
#print axioms SelfNormalized.CountedGaussianTail.multiple
