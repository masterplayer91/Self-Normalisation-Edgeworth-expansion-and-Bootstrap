import CubicFaceCorrection
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion Cramer Specification Experiments GrowingGaussian
open ProjectedSandwich (event factorLaw)
def lowerEvent {k}(s:Fin k→Bool)(t:V k):Set (V k):=
  {x |∀i,if s i then x i<t i else x i≤t i}

theorem lower_event_reflect {k}(s:Fin k→Bool)(t x:V k):x∈lowerEvent s t ↔ -x∈event s (-t):=by
  apply forall_congr';intro i
  change (if s i then x i<t i else x i≤t i) ↔ WildFourier.face (s i) (-t i) (-x i)
  cases s i <;> simp [WildFourier.face]

theorem lower_event_meas {k}(s:Fin k→Bool)(t:V k):MeasurableSet (lowerEvent s t):=by
  have eq:lowerEvent s t=(fun x:V k=>-x) ⁻¹' event s (-t):=by ext x;exact lower_event_reflect s t x
  rw [eq];exact measurable_neg (FixedDimension.eventMeas s _)

theorem sample_reflect {k n Ω}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→V k)(xm:Measurable X)
    (s:Fin k→Bool)(t:V k):
    (transformedLaw (n:=n) μ (fun x=> -X x)).real (event s (-t))=
    (transformedLaw (n:=n) μ X).real (lowerEvent s t):=by
  rw [measureReal_def,measureReal_def,transformedLaw,transformedLaw,
      Measure.map_apply (normalizedSum_measurable _ xm.neg) (FixedDimension.eventMeas s _),
      Measure.map_apply (normalizedSum_measurable _ xm) (lower_event_meas s _)]
  congr 2;ext x
  have eq:normalizedSum (fun y=> -X y) x= -normalizedSum X x:=by ext j;simp [normalizedSum,neg_div]
  change normalizedSum (fun y=> -X y) x∈event s (-t) ↔ normalizedSum X x∈lowerEvent s t
  rw [eq];exact (lower_event_reflect s t (normalizedSum X x)).symm

theorem reference_reflect {k}(A:Matrix (Fin k) (Fin k) ℝ)(s:Fin k→Bool)(t:V k):
    (factorLaw (-A)).real (event s (-t))=(factorLaw A).real (lowerEvent s t):=by
  have mm(B:Matrix (Fin k) (Fin k) ℝ):Measurable B.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  rw [measureReal_def,measureReal_def,factorLaw,factorLaw,Measure.map_apply (mm _) (FixedDimension.eventMeas s _),
      Measure.map_apply (mm _) (lower_event_meas s _)]
  congr 2;ext x
  change (-A).mulVec x∈event s (-t) ↔ A.mulVec x∈lowerEvent s t
  rw [Matrix.neg_mulVec];exact (lower_event_reflect s t (A.mulVec x)).symm

theorem neg_word {k}(F:V k→ℝ)(w:List (Fin k))(u:V k):
    ddWord (fun x=>F (-x)) w u=(-1:ℝ)^w.length*ddWord F w (-u):=by
  induction w generalizing u with
  | nil=>simp [ddWord]
  | cons j w ih=>
    have d(t:ℝ): -perturb u j t=perturb (-u) j (-t):=by
      ext i;by_cases q:i=j
      · subst i;simp [perturb,add_comm]
      · simp [perturb,q]
    change deriv (fun t:ℝ=>ddWord (fun x=>F (-x)) w (perturb u j t)) 0=_
    simp_rw [ih,d]
    rw [deriv_const_mul_field]
    have f:=deriv_comp_neg (fun a:ℝ=>ddWord F w (perturb (-u) j a)) 0
    simp only [neg_zero] at f
    rw [f]
    simp only [neg_zero,List.length_cons,ddWord,pow_succ];ring

theorem reference_word_reflect {k}(A:Matrix (Fin k) (Fin k) ℝ)(t:V k)(w:List (Fin k)):
    ddWord (factorBox (-A) (fun j=>Ici ((-t) j))) w 0=
    (-1:ℝ)^w.length *ddWord (factorBox A (fun j=>Iic (t j))) w 0:=by
  have eq:factorBox (-A) (fun j=>Ici ((-t) j))=fun u=>factorBox A (fun j=>Iic (t j)) (-u):=by
    funext u;unfold factorBox;congr 1;ext x;apply forall_congr';intro j
    simp only [Matrix.neg_mulVec,Pi.neg_apply,Set.mem_Ici,Set.mem_Iic];constructor <;> intro h <;> linarith
  rw [eq,neg_word,neg_zero]

#print axioms reference_word_reflect
end SelfNormalized.EmpiricalCube
