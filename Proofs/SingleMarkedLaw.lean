import ActualExtremeRectangle
namespace SelfNormalized.SingleMarkedLaw
open MeasureTheory ProbabilityTheory Set Real CountedGaussianTail CountedSampling CountedTailExpansion
open PositiveScalar ActualOneMark MomentSeparation SharpArbitraryMarks Student
open scoped ENNReal
noncomputable section
def event (m:ℕ) (x:ℝ):Set ((Fin m→ℝ)×ℝ) :={t|x<stat t.1 t.2}
theorem measurable_event (m:ℕ) (x:ℝ):MeasurableSet (event m x):=by unfold event stat total sumsq;apply measurableSet_lt measurable_const;fun_prop
def joint (m:ℕ) (ν:Measure ℝ) (x:ℝ):ℝ≥0∞:=(iidNormal m |>.prod ν) (event m x)

theorem singleton (m:ℕ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (x:ℝ):
 fixed (m+1) 1 ν x=(joint m ν x).toReal := by
  unfold fixed
  rw [blocks_eq]
  let e:=MeasurableEquiv.funUnique (Fin 1) ℝ
  have h:MeasurePreserving (Prod.map id e) ((iidNormal m).prod (Measure.pi fun _:Fin 1=>ν)) ((iidNormal m).prod ν):=
    (MeasurePreserving.id _).prod (measurePreserving_funUnique ν (Fin 1))
  have he:=h.measure_preimage (measurable_event m x).nullMeasurableSet
  unfold joint
  rw [←he]
  change ((iidNormal m).prod (Measure.pi fun _:Fin 1=>ν)).real _=_
  congr 1
  ext t
  change x<Deletion.root (Sum.elim t.1 t.2) ↔ x<stat t.1 (e t.2)
  unfold Deletion.root stat total sumsq
  simp [Fintype.sum_sum_type,e,Fin.sum_univ_one]

variable {I:Type*} [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
theorem fully_marked (W:Weights I) (a:I→ℝ) (A x:ℝ) (m:ℕ):
 joint m (scaled W a 1 A 1) x =
 ∑j,ENNReal.ofReal (W.mass j)*(ENNReal.ofReal (1/2:ℝ)*
  (joint m (gaussianReal (-(A*a j)) 1) x+joint m (gaussianReal (A*a j) 1) x)) := by
  classical
  have v:ArbitraryDensity.stdVar 1=1:=by ext;norm_num [ArbitraryDensity.stdVar]
  letI:=row_prob W a (by norm_num : 0≤(1:ℝ)) (by norm_num) A 1
  let s:=event m x
  have hs:=measurable_event m x
  unfold joint
  simp_rw [Measure.prod_apply_symm hs]
  rw [mix_identity W a (by norm_num : 0≤(1:ℝ)) (by norm_num),lintegral_finset_sum_measure]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_smul_measure,ArbitraryDensity.scalar_mixture]
  simp only [sub_self,ENNReal.ofReal_zero,zero_smul,zero_add,v,div_one,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,mul_add]

end
end SelfNormalized.SingleMarkedLaw
#print axioms SelfNormalized.SingleMarkedLaw.fully_marked
