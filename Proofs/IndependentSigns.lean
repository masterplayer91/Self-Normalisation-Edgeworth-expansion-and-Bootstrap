import IndependentFromScalar
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set
open scoped BigOperators

def reflected (μ:Measure ℝ):Measure ℝ:=μ.map Neg.neg
instance reflectedProb (μ:Measure ℝ)[IsProbabilityMeasure μ]:IsProbabilityMeasure (reflected μ):=
    isProbabilityMeasure_map measurable_neg.aemeasurable

theorem reflectCubic (μ:Measure ℝ):
    (∫t:ℝ,t^3 ∂reflected μ)= -(∫t:ℝ,t^3 ∂μ):=by
  rw [reflected,integral_map measurable_neg.aemeasurable (by fun_prop : AEStronglyMeasurable (fun t:ℝ=>t^3) _)]
  have e:(fun t:ℝ=>(-t)^3)=(fun t:ℝ=> -(t^3)):=by ext t;ring
  rw [e,integral_neg]

theorem reflectSample {n:ℕ}(μ:Measure ℝ)[IsProbabilityMeasure μ](S:Set ℝ)(mS:MeasurableSet S):
    scalarMass n (reflected μ) S=scalarMass n μ ((fun t:ℝ=>-t) ⁻¹' S):=by
  have pf:MeasurePreserving (fun t:ℝ=> -t) μ (reflected μ):=⟨measurable_neg,rfl⟩
  have mp:=measurePreserving_pi (fun _:Fin n=>μ) (fun _:Fin n=>reflected μ) (fun _=>pf)
  have mr:Measurable (Student.selfRoot (n:=n)):=by unfold Student.selfRoot Student.total Student.sumsq;fun_prop
  have s:=mp.measure_preimage (mr mS).nullMeasurableSet
  have neg (x:Fin n→ℝ):Student.selfRoot (fun j=> -x j) = -Student.selfRoot x:=by
    simp [Student.selfRoot,Student.total,Student.sumsq,Finset.sum_neg_distrib,neg_div]
  have eq:(fun x:Fin n→ℝ=>fun j=>-x j) ⁻¹' (Student.selfRoot ⁻¹' S)=
      Student.selfRoot ⁻¹' ((fun t:ℝ=>-t) ⁻¹' S):=by
    ext x;simp only [Set.mem_preimage,neg]
  exact congrArg ENNReal.toReal (s.symm.trans (congrArg (Measure.pi (fun _:Fin n=>μ)) eq))

theorem scalarToCDF {n:ℕ}(μ:Measure ℝ)[IsProbabilityMeasure μ]{q u v H:ℝ}
    (hpos:∀x:ℝ,0≤x→x≤H→
      |scalarMass n μ (Ioi x)-(1-gaussianCdf x)+(√(n:ℝ))⁻¹*skewFace (∫t:ℝ,t^3 ∂μ) x|≤
        rowBudget q u v 0 x*(1-gaussianCdf x))
    (hneg:∀x:ℝ,0≤x→x≤H→
      |scalarMass n (reflected μ) (Ici x)-(1-gaussianCdf x)+
          (√(n:ℝ))⁻¹*skewFace (∫t:ℝ,t^3 ∂reflected μ) x|≤rowBudget q u v 0 x*(1-gaussianCdf x)):
    ∀x,|x|≤H→|Fcdf n μ x-gaussianCdf x-(√(n:ℝ))⁻¹*skewFace (∫t:ℝ,t^3 ∂μ) x|≤
        rowBudget q u v 0 x*Gtail x:=by
  intro x hx
  rw [GtailAbs]
  by_cases x0:0≤x
  · rw [abs_of_nonneg x0] at hx ⊢
    have ht:scalarMass n μ (Ioi x)=1-Fcdf n μ x:=by
      have mr:Measurable (Student.selfRoot (n:=n)):=by unfold Student.selfRoot Student.total Student.sumsq;fun_prop
      unfold Fcdf scalarMass
      simpa only [←Set.compl_Iic,Set.preimage_compl,measureReal_compl (mr measurableSet_Iic),measureReal_univ_eq_one]
    have h:=hpos x x0 hx
    rw [ht] at h
    apply h.trans_eq';rw [←abs_neg (Fcdf n μ x-gaussianCdf x-_ )];congr 1;ring
  · rw [abs_of_neg (lt_of_not_ge x0)] at hx ⊢
    have hh:=hneg (-x) (by linarith) hx
    have S:(fun t:ℝ=> -t) ⁻¹' Ici (-x)=Iic x:=by ext y;simp
    have t:scalarMass n (reflected μ) (Ici (-x))=Fcdf n μ x:=by rw [reflectSample _ _ measurableSet_Ici,S];rfl
    rw [t,reflectCubic,GcdfNeg,sub_sub_cancel] at hh
    rw [GcdfNeg,sub_sub_cancel]
    simp only [skewFace,neg_sq,density_closed,neg_mul,neg_div,abs_neg,rowBudget] at hh ⊢
    simpa only [mul_neg,←sub_eq_add_neg] using hh

end SelfNormalized.IndependentExpansion
