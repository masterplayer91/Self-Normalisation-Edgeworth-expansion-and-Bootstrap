import IndependentJoin
import IndependentWeights
noncomputable section
namespace SelfNormalized.IndependentExpansion
open RectangleProduct Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set
open scoped BigOperators

def Gtail (x:ℝ):ℝ:=min (gaussianCdf x) (1-gaussianCdf x)

theorem GcdfUnit (x:ℝ):gaussianCdf x∈Icc 0 1:=by
  exact ⟨ENNReal.toReal_nonneg,by
    have h:=measureReal_mono (μ:=gaussianReal 0 1) (Set.subset_univ (Iic x));simpa [gaussianCdf,Measure.real] using h⟩
theorem GcdfMono:Monotone gaussianCdf:=fun _ _ h=>measureReal_mono (Set.Iic_subset_Iic.mpr h)

theorem GcdfNeg (x:ℝ):gaussianCdf (-x)=1-gaussianCdf x:=by
  let μ:=gaussianReal 0 1
  have h:=CentralCube.scalar_reflection.measure_preimage (s:=Iic (-x)) measurableSet_Iic.nullMeasurableSet
  have ep:(fun a:ℝ=> -a) ⁻¹' Iic (-x)=Ici x:=by ext y;simp
  letI:NoAtoms μ:=⟨fun x=>gaussianReal_absolutelyContinuous (0:ℝ) one_ne_zero (measure_singleton x)⟩
  have ia: μ (Ioi x)=μ (Ici x):=measure_congr Ioi_ae_eq_Ici
  rw [ep] at h
  change μ.real (Iic (-x))=1-μ.real (Iic x)
  rw [←measureReal_univ_eq_one (μ:=μ),←measureReal_compl measurableSet_Iic,Set.compl_Iic]
  exact congrArg ENNReal.toReal (h.symm.trans ia.symm)

theorem GtailAbs (x:ℝ):Gtail x=1-gaussianCdf |x|:=by
  by_cases x0:0≤x
  · rw [Gtail,abs_of_nonneg x0,min_eq_right]
    rw [←GcdfNeg];exact GcdfMono (by linarith)
  · rw [Gtail,abs_of_neg (lt_of_not_ge x0),GcdfNeg,sub_sub_cancel,min_eq_left]
    rw [←GcdfNeg];exact GcdfMono (by linarith)

theorem GtailNonneg (x:ℝ):0≤Gtail x:=by rw [GtailAbs];exact sub_nonneg.mpr (GcdfUnit _).2

theorem smallFace (γ x:ℝ):
    |skewFace γ x|≤exp 2*|γ| *(1+|x|)^3*Gtail x:=by
  let y:=|x|
  let Q:=fun u=>1-gaussianCdf u
  have y0:0≤y:=abs_nonneg _
  have q0:0≤Q y:=sub_nonneg.mpr (GcdfUnit _).2
  have mill (u:ℝ):u*density u≤(1+u^2)*Q u:=GaussianTailMoment.mills_lower u
  have phi (u:ℝ):0≤density u:=gaussianPDFReal_nonneg ..
  have epos:1≤exp 2:=Real.one_le_exp_iff.mpr (by norm_num)
  have shape:density y≤2*exp 2*(1+y)*Q y:=by
    by_cases y1:1≤y
    · have m:=mill y
      have poly:1+y^2≤y*(1+y):=by linarith
      have xy:y*density y≤y*((1+y)*Q y):=m.trans (by nlinarith [mul_le_mul_of_nonneg_right poly q0])
      have :=le_of_mul_le_mul_left xy (show 0<y by linarith)
      calc _≤(1+y)*Q y:=this
           _≤_:=by nlinarith [mul_nonneg (show 0≤2*exp 2-1 by linarith) (mul_nonneg (by linarith : 0≤1+y) q0)]
    · have q1:Q 1≤Q y:=by dsimp [Q];linarith [GcdfMono (le_of_not_ge y1)]
      have d1:density 1≤2*Q y:=by have h:=mill 1;norm_num at h;linarith
      have d:density y≤exp 2*density 1:=by
        rw [density_closed,density_closed]
        rw [show exp 2*((√(2*Real.pi))⁻¹*exp (-(1:ℝ)^2/2))=
             (√(2*Real.pi))⁻¹*exp (2-1^2/2) by rw [sub_eq_add_neg,exp_add];ring]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [sq_nonneg y])) (by positivity)
      have t:=d.trans (mul_le_mul_of_nonneg_left d1 (exp_pos _).le)
      nlinarith [mul_nonneg (mul_nonneg (exp_pos 2).le y0) q0]
  have phiy:density x=density y:=by rw [density_closed,density_closed,sq_abs]
  have xy:x^2=y^2:=(sq_abs x).symm
  simp only [skewFace,abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤1+2*x^2),
    abs_of_nonneg (phi x),abs_of_nonneg (by norm_num :(0:ℝ)≤6),phiy,xy,GtailAbs]
  rw [abs_of_nonneg (by positivity : 0≤1+2*y^2),abs_of_nonneg (phi y)]
  change |γ| *(1+2*y^2)*density y/6≤exp 2*|γ| *(1+y)^3*Q y
  have r: (1+2*y^2)*(2*(1+y))≤6*(1+y)^3:=by nlinarith [sq_nonneg y,pow_nonneg y0 3]
  have h:=mul_le_mul_of_nonneg_left shape (mul_nonneg (abs_nonneg γ) (by positivity : 0≤1+2*y^2))
  have t:=mul_le_mul_of_nonneg_right r (mul_nonneg (mul_nonneg (exp_pos 2).le (abs_nonneg γ)) q0)
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<6)).2
  calc _ ≤ _:=h
       _=(1+2*y^2)*(2*(1+y))*(exp 2*|γ| *Q y):=by ring
       _≤_:=t
       _=_:=by ring

def Fcdf (n:ℕ)(μ:Measure ℝ)(x:ℝ):ℝ:=scalarMass n μ (Iic x)
theorem FcdfMono (n:ℕ)(μ:Measure ℝ)[IsProbabilityMeasure μ]:Monotone (Fcdf n μ):=
  fun _ _ ab=>measureReal_mono (Set.preimage_mono (Iic_subset_Iic.mpr ab))
theorem FcdfUnit (n:ℕ)(μ:Measure ℝ)[IsProbabilityMeasure μ](x:ℝ):Fcdf n μ x∈Icc 0 1:=by
  exact ⟨ENNReal.toReal_nonneg,by
    have h:=measureReal_mono (μ:=Measure.pi (fun _:Fin n=>μ)) (Set.subset_univ (Student.selfRoot ⁻¹' Iic x))
    simpa [Fcdf,scalarMass,Measure.real] using h⟩

theorem intervalFcdf {n:ℕ}(μ:Measure ℝ)[IsProbabilityMeasure μ](a b:ℝ)(ab:a≤b):
    scalarMass n μ (Ioc a b)=Fcdf n μ b-Fcdf n μ a:=by
  have e:Ioc a b=Iic b\Iic a:=by ext x;simp [and_comm]
  have m:Measurable (Student.selfRoot (n:=n)):=by unfold Student.selfRoot Student.total Student.sumsq;fun_prop
  change (Measure.pi (fun _:Fin n=>μ)).real _=(Measure.pi (fun _:Fin n=>μ)).real _-_
  rw [e,preimage_diff,measureReal_diff (preimage_mono (Iic_subset_Iic.mpr ab)) (m measurableSet_Iic)];rfl

end SelfNormalized.IndependentExpansion
