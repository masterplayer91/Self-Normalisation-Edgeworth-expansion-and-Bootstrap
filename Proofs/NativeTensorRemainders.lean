import UniformRowAmplitude
import PhysicalThreeJet
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

def amplitudeResidual (g:ℝ→ℝ):ℝ:=g 1-(g 0+iteratedDeriv 1 g 0+iteratedDeriv 2 g 0/2)

theorem amplitude_linear {g h:ℝ→ℝ}(sg:ContDiff ℝ 2 g)(sh:ContDiff ℝ 2 h)(a b:ℝ):
    amplitudeResidual (fun t=>a*g t+b*h t)=a*amplitudeResidual g+b*amplitudeResidual h:=by
  have d(i:ℕ)(hi:i≤2):iteratedDeriv i (fun t=>a*g t+b*h t) 0=a*iteratedDeriv i g 0+b*iteratedDeriv i h 0:=by
    have gs:ContDiffAt ℝ i g 0:=(sg.of_le (by exact_mod_cast hi)).contDiffAt
    have hs:ContDiffAt ℝ i h 0:=(sh.of_le (by exact_mod_cast hi)).contDiffAt
    exact (iteratedDeriv_add (g:=fun t=>b*h t) (f:=fun t=>a*g t) (contDiffAt_const.mul gs) (contDiffAt_const.mul hs)).trans (congrArg₂ (·+·) (iteratedDeriv_const_mul gs a) (iteratedDeriv_const_mul hs b))
  simp only [amplitudeResidual,d 1 (by decide),d 2 (by decide)];ring

def ampOp (v:RowShape E)(w t:ℝ)(f:E→ℝ)(z:E):ℝ:=liftedAmplitude v w f (z,w*t)
def curveRem (v:RowShape E)(w:ℝ)(f:E→ℝ)(z:E):ℝ:=
    primitiveRem (w • v 0) (w^2 • v 1) (w^3 • v 2+w^4 • v 3) f z

theorem curve_weight (v:RowShape E)(z:E)(w t:ℝ):
    z+rowCurve v (w*t)= polynomialRowPath z (w • v 0) (w^2 • v 1) (w^3 • v 2) (w^4 • v 3) t:=by
  simp only [rowCurve,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,pow_one,smul_smul,mul_pow,polynomialRowPath]
  norm_num [add_assoc,mul_comm] <;> rfl

theorem ampOp_residual (v:RowShape E)(w:ℝ)(f:E→ℝ)(sf:ContDiff ℝ 2 f)(z:E):
    amplitudeResidual (fun t=>ampOp v w t f z)=curveRem v w f z:=by
  let g:=fun t=>f (z+rowCurve v (w*t))
  have eq:(fun t=>ampOp v w t f z)=ᶠ[𝓝 0]g:=by
    have at0:ContinuousAt (fun t:ℝ=>(z,w*t)) 0:=by fun_prop
    exact (lift_near_zero v w f z).comp_tendsto (by simpa using at0.tendsto)
  have en:ampOp v w 1 f z=g 1:=by simpa [ampOp,g] using lift_at_endpoint v w f z
  have ep:amplitudeResidual (fun t=>ampOp v w t f z)=amplitudeResidual g:=by
    unfold amplitudeResidual;exact congrArg₂ (·-·) en (congrArg₂ (·+·) (congrArg₂ (·+·) eq.eq_of_nhds (eq.iteratedDeriv_eq 1)) (congrArg (·/2) (eq.iteratedDeriv_eq 2)))
  have eg:g=fun t=>f (polynomialRowPath z (w • v 0) (w^2 • v 1) (w^3 • v 2) (w^4 • v 3) t):=funext fun t=>congrArg f (curve_weight ..)
  rw [ep,eg];exact native_amplitude_remainder sf z _ _ _ _

/-- A scalar residual can pass an independent frozen row update exactly;
the latter is a finite linear combination of spatial translations. -/
theorem pass_frozen_amplitude (v:RowShape E)(w t:ℝ)(F:E→ℝ→ℝ)(sf:∀x,ContDiff ℝ 2 (F x))(z:E):
    amplitudeResidual (fun u=>ampOp v w t (fun x=>F x u) z)=
      ampOp v w t (fun x=>amplitudeResidual (F x)) z:=by
  unfold ampOp liftedAmplitude
  exact amplitude_linear (sf _) (sf _) _ _

private theorem lift_curve_smooth (v:RowShape E)(w:ℝ){f:E→ℝ}(sf:ContDiff ℝ 2 f)(z:E):
    ContDiff ℝ 2 (fun t=>ampOp v w t f z):=(lifted_contDiff v w sf).comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id))

theorem two_amplitude_remainders (a b:RowShape E)(u v:ℝ){f:E→ℝ}(sf:ContDiff ℝ 4 f)(z:E):
    amplitudeResidual (fun s=>amplitudeResidual (fun t=>ampOp a u s (ampOp b v t f) z))=
       curveRem a u (curveRem b v f) z:=by
  have s2:ContDiff ℝ 2 f:=sf.of_le (by decide)
  have sR:ContDiff ℝ 2 (curveRem b v f):=primitive_smooth (i:=2) _ _ _ sf
  have e(s):amplitudeResidual (fun t=>ampOp a u s (ampOp b v t f) z)=ampOp a u s (curveRem b v f) z:=by
    rw [pass_frozen_amplitude a u s (fun x t=>ampOp b v t f x) (lift_curve_smooth b v s2) z]
    simp_rw [ampOp_residual b v f s2]
  simp_rw [e];exact ampOp_residual a u _ sR z

theorem three_amplitude_remainders (a b c:RowShape E)(u v w:ℝ){f:E→ℝ}(sf:ContDiff ℝ 6 f)(z:E):
    amplitudeResidual (fun s=>amplitudeResidual (fun t=>amplitudeResidual
      (fun r=>ampOp a u s (ampOp b v t (ampOp c w r f)) z)))=
       curveRem a u (curveRem b v (curveRem c w f)) z:=by
  have s2:ContDiff ℝ 2 f:=sf.of_le (by decide)
  have s4:ContDiff ℝ 4 (curveRem c w f):=primitive_smooth (i:=4) _ _ _ sf
  have e(s t):amplitudeResidual (fun r=>ampOp a u s (ampOp b v t (ampOp c w r f)) z)=ampOp a u s (ampOp b v t (curveRem c w f)) z:=by
    have sm(x:E):ContDiff ℝ 2 (fun r=>ampOp b v t (ampOp c w r f) x):=by
      unfold ampOp liftedAmplitude
      exact (contDiff_const.mul (lift_curve_smooth _ _ s2 _)).add (contDiff_const.mul (lift_curve_smooth _ _ s2 _))
    rw [pass_frozen_amplitude a u s (fun x r=>ampOp b v t (ampOp c w r f) x) sm z]
    simp_rw [pass_frozen_amplitude b v t (fun x r=>ampOp c w r f x) (lift_curve_smooth c w s2)]
    simp_rw [ampOp_residual c w f s2]
  simp_rw [e];exact two_amplitude_remainders a b u v s4 z

end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.three_amplitude_remainders
