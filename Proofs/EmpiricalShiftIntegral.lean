import EmpiricalDensityIdentity
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory ProbabilityTheory Set Finset Real Filter
open scoped BigOperators Topology ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
variable {p:ℕ}{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F]

def shiftIntegral (A:Set (EV p))(f:EV p→F)(v:EV p):F:=∫y in A,f (y+v)

/-- A polynomial spatial envelope on derivatives gives an integrable majorant on
a unit neighborhood of an arbitrary, possibly unbounded, shift. -/
theorem local_shift_weight {f:EV p→F}{K:ℕ}{C:ℝ}(c0:0≤C)
    (bd:∀z,(1+‖z‖)^K*‖f z‖≤C)(wanted:EV p)(v y:EV p)(hv:‖v‖≤‖wanted‖+1):
    ‖f (y+v)‖≤(C*(2+‖wanted‖)^K)*(1+‖y‖)^(-(K:ℝ)):=by
  have D:1+‖y‖≤(1+‖y+v‖)*(2+‖wanted‖):=by
    have n:‖y‖≤‖y+v‖+‖v‖:=by simpa using norm_sub_le (y+v) v
    nlinarith only [hv,n,norm_nonneg (y+v),mul_nonneg (norm_nonneg (y+v)) (norm_nonneg wanted)]
  rw [rpow_neg (by positivity),rpow_natCast,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have q:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity:0≤1+‖y‖) D K) (norm_nonneg (f (y+v)))
  rw [mul_pow] at q;apply q.trans
  calc (1+‖y+v‖)^K*(2+‖wanted‖)^K*‖f (y+v)‖=((1+‖y+v‖)^K*‖f (y+v)‖)*(2+‖wanted‖)^K:=by ring
       _≤_:=mul_le_mul_of_nonneg_right (bd _) (by positivity)

theorem shift_int {f:EV p→F}{K:ℕ}(kp:p<K)
    (mf:Continuous f){C:ℝ}(cp:0≤C)(bd:∀z,(1+‖z‖)^K*‖f z‖≤C)(v:EV p):
    Integrable (fun y=>f (y+v)):=by
  have iw:Integrable (fun w:EV p=>(1+‖w‖)^(-(K:ℝ))):=by apply integrable_one_add_norm;simpa [EV] using (show (p:ℝ)<K by exact_mod_cast kp)
  apply (iw.const_mul (C*(2+‖v‖)^K)).mono' (mf.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  exact ae_of_all _ fun y=>local_shift_weight cp bd v v y (by linarith)

/-- Differentiate a shifted set integral, with its true probability derivative
as the integral of the density derivative. No regularity of the set is needed. -/
theorem shift_once {f:EV p→F}{K:ℕ}(kp:p<K)(A:Set (EV p))
    (df:Differentiable ℝ f)(der:Continuous (fderiv ℝ f))
    {C C':ℝ}(Cp:0≤C)(dp:0≤C')(b0:∀z,(1+‖z‖)^K*‖f z‖≤C)
    (b1:∀z,(1+‖z‖)^K*‖fderiv ℝ f z‖≤C')(v:EV p):
    HasFDerivAt (shiftIntegral A f) (shiftIntegral A (fderiv ℝ f) v) v:=by
  let R:=(volume:Measure (EV p)).restrict A
  let maj:=fun y:EV p=>(C'*(2+‖v‖)^K)*(1+‖y‖)^(-(K:ℝ))
  have iw:Integrable (fun w:EV p=>(1+‖w‖)^(-(K:ℝ))):=by apply integrable_one_add_norm;simpa [EV] using (show (p:ℝ)<K by exact_mod_cast kp)
  have iM:Integrable maj R:=(iw.const_mul (C'*(2+‖v‖)^K)).integrableOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=R) (F:=fun v y=>f (y+v))
    (F':=fun v y=>fderiv ℝ f (y+v)) (bound:=maj) (by norm_num:0<(1:ℝ))
    (Eventually.of_forall fun u=>(df.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (shift_int kp df.continuous Cp b0 v).integrableOn (der.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun y u hu=>local_shift_weight dp b1 v u y (by
      have hn:‖u-v‖<1:=by simpa only [Metric.mem_ball,dist_eq_norm] using hu
      have H:=norm_sub_norm_le u v;linarith)) iM
    (ae_of_all _ fun y u _=>by simpa using ((df (y+u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_add y)))

/-- Every order of differentiation commutes with a translated, possibly
unbounded acceptance region. No surface regularity or independent cutoff
is used. -/
theorem shift_all {f:EV p→F}{K r:ℕ}(kp:p<K)(A:Set (EV p))(sm:ContDiff ℝ ((r+1:ℕ):ℕ) f)
    (C:ℕ→ℝ)(pos:∀j,j≤r+1→0≤C j)
    (bd:∀j,j≤r+1→∀z,(1+‖z‖)^K*‖iteratedFDeriv ℝ j f z‖≤C j):
    ContDiff ℝ (r:ℕ) (shiftIntegral A f) ∧
    ∀j,j≤r→iteratedFDeriv ℝ j (shiftIntegral A f)=shiftIntegral A (iteratedFDeriv ℝ j f):=by
  have step(j:ℕ)(jr:j≤r)(v:EV p):HasFDerivAt (shiftIntegral A (iteratedFDeriv ℝ j f))
      (shiftIntegral A (fderiv ℝ (iteratedFDeriv ℝ j f)) v) v:=by
    have jlt:j<r+1:=by omega
    have con:Continuous (fderiv ℝ (iteratedFDeriv ℝ j f)):=by
      rw [fderiv_iteratedFDeriv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (j+1)=>EV p) F).continuous.comp (sm.continuous_iteratedFDeriv (by exact_mod_cast jlt))
    apply shift_once kp A (sm.differentiable_iteratedFDeriv (by exact_mod_cast jlt)) con (pos j (by omega)) (pos (j+1) (by omega)) (bd j (by omega))
    intro z;rw [norm_fderiv_iteratedFDeriv];exact bd (j+1) (by omega) z
  have eqfn(j:ℕ)(jr:j≤r+1):iteratedFDeriv ℝ j (shiftIntegral A f)=shiftIntegral A (iteratedFDeriv ℝ j f):=by
    induction j with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp]
      funext v
      have eq:= ((continuousMultilinearCurryFin0 ℝ (EV p) F).symm.toContinuousLinearEquiv.integral_comp_comm
        (μ:=volume.restrict A) (fun y=>f (y+v))).symm
      exact eq
    | succ j ih =>
      rw [iteratedFDeriv_succ_eq_comp_left,iteratedFDeriv_succ_eq_comp_left,ih (by omega)]
      funext v
      dsimp only [Function.comp_apply]
      rw [(step j (by omega) v).fderiv]
      let iso:(EV p →L[ℝ] ContinuousMultilinearMap ℝ (fun _:Fin j=>EV p) F) ≃L[ℝ]
        ContinuousMultilinearMap ℝ (fun _:Fin (j+1)=>EV p) F:=(continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (j+1)=>EV p) F).symm.toContinuousLinearEquiv
      let φ:EV p→(EV p→L[ℝ]ContinuousMultilinearMap ℝ (fun _:Fin j=>EV p) F):=
        fun y=>fderiv ℝ (iteratedFDeriv ℝ j f) (y+v)
      change iso (∫y in A,φ y) = ∫y in A,iso (φ y)
      exact (ContinuousLinearEquiv.integral_comp_comm (𝕜:=ℝ) (E:=EV p→L[ℝ]ContinuousMultilinearMap ℝ (fun _:Fin j=>EV p) F) (F:=ContinuousMultilinearMap ℝ (fun _:Fin (j+1)=>EV p) F) (μ:=volume.restrict A) iso φ).symm
  refine ⟨contDiff_of_differentiable_iteratedFDeriv (fun j hj v=>?_),fun j hj=>eqfn j (by omega)⟩
  have jr:j≤r:=by exact_mod_cast hj
  rw [eqfn j (by omega)]
  exact (step j jr v).differentiableAt

/-- The derivative norm bound is uniform over all sets A and all shifts.
It is exactly bounded by the L¹ norm of the corresponding density derivative. -/
theorem shift_norm {f:EV p→F}{K r:ℕ}(kp:p<K)(A:Set (EV p))(sm:ContDiff ℝ ((r+1:ℕ):ℕ) f)
    (C:ℕ→ℝ)(pos:∀j,j≤r+1→0≤C j)
    (bd:∀j,j≤r+1→∀z,(1+‖z‖)^K*‖iteratedFDeriv ℝ j f z‖≤C j)(v:EV p):
    ‖iteratedFDeriv ℝ r (shiftIntegral A f) v‖≤∫y:EV p,‖iteratedFDeriv ℝ r f y‖:=by
  have gj:=bd r (by omega)
  rw [(shift_all kp A sm C pos bd).2 r le_rfl]
  apply (norm_integral_le_integral_norm _).trans
  have it:=shift_int kp (sm.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_succ r))
    (pos r (by omega)) gj v
  apply (setIntegral_le_integral it.norm (ae_of_all _ fun x=>norm_nonneg _)).trans_eq
  exact integral_add_right_eq_self (fun y=>‖iteratedFDeriv ℝ r f y‖) v

end SelfNormalized.EmpiricalOrdinary
