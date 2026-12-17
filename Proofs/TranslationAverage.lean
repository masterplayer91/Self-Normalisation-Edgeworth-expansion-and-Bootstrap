import CompactCommonNoise
import AllOrderIntegral
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open BootstrapInterpolation
universe u
variable {E:Type u}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
/-- All spatial derivatives of a bounded smooth score may be integrated against
arbitrary independent frozen rows. The law of the latter needs no moments. -/
theorem translate_average (μ:Measure E)[IsProbabilityMeasure μ](r:ℕ)(C:ℝ):
    ∀{F:Type u}[NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F](f:E→F),
    ContDiff ℝ r f → (∀j≤r,∀x,‖iteratedFDeriv ℝ j f x‖≤C) →
    let H:=fun x=>∫y,f (x+y) ∂μ
    ContDiff ℝ r H ∧ ∀j≤r,∀x,‖iteratedFDeriv ℝ j H x‖≤C:=by
  induction r with
  | zero=>
    intro F _ _ _ f fd bd H
    have fb(x):‖f x‖≤C:=by simpa only [norm_iteratedFDeriv_zero] using bd 0 (by decide) x
    refine ⟨contDiff_zero.mpr ?_,?_⟩
    · apply continuous_iff_continuousAt.mpr;intro x
      exact tendsto_integral_filter_of_dominated_convergence (fun _=>C)
        (Eventually.of_forall (fun x=>(fd.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable))
        (Eventually.of_forall (fun t=>ae_of_all _ (fun z=>fb (t+z)))) (integrable_const _)
        (ae_of_all _ (fun z=>(fd.continuous.comp (continuous_id.add continuous_const)).continuousAt))
    · intro j j0 x;have hj:j=0:=Nat.eq_zero_of_le_zero j0
      subst j;rw [norm_iteratedFDeriv_zero]
      simpa [H] using norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun y=>f (x+y)) (ae_of_all _ (fun z=>fb (x+z)))
  | succ r ih=>
    intro F _ _ _ f fd bd H
    let d:=fderiv ℝ f
    have fdr:ContDiff ℝ r d:=fd.fderiv_right (m:=r) (by simp)
    have bdr(j:ℕ)(jr:j≤r)(x:E):‖iteratedFDeriv ℝ j d x‖≤C:=by
      rw [show d=fderiv ℝ f from rfl,norm_iteratedFDeriv_fderiv];exact bd _ (Nat.succ_le_succ jr) x
    obtain ⟨dr,drb⟩:=ih d fdr bdr
    let Hd:=fun x=>∫y,d (x+y) ∂μ
    have fb(x):‖f x‖≤C:=by simpa only [norm_iteratedFDeriv_zero] using bd 0 (Nat.zero_le _) x
    have db(x):‖d x‖≤C:=by simpa only [norm_iteratedFDeriv_zero] using bdr 0 (Nat.zero_le _) x
    have hd(x):HasFDerivAt H (Hd x) x:=by
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ) (bound:=fun _=>C) (F:=fun x y=>f (x+y)) (F':=fun x y=>d (x+y)) (by norm_num:(0:ℝ)<1)
      · exact Eventually.of_forall (fun t=>(fd.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      · exact (integrable_const C).mono' ((fd.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable) (ae_of_all _ fun y=>fb _)
      · exact (fdr.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      · exact ae_of_all _ fun z t _=>db _
      · exact integrable_const C
      · apply ae_of_all;intro y t _
        have der:HasFDerivAt f (d (t+y)) (t+y):=(fd.differentiable (by simp) _).hasFDerivAt
        have plus:HasFDerivAt (fun t:E=>t+y) (ContinuousLinearMap.id ℝ E) t:=(hasFDerivAt_id t).add_const y
        simpa using der.comp t plus
    refine ⟨contDiff_succ_iff_hasFDerivAt.mpr ⟨Hd,dr,hd⟩,?_⟩
    intro j ir x;cases j with
    | zero=>rw [norm_iteratedFDeriv_zero];simpa [H] using norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun y=>f (x+y)) (ae_of_all _ (fun z=>fb (x+z)))
    | succ j=>
      have tt:fderiv ℝ H=Hd:=funext (fun t=>(hd t).fderiv)
      rw [←norm_iteratedFDeriv_fderiv,tt];exact drb j (Nat.le_of_succ_le_succ ir) x
end SelfNormalized.OrdinaryCLT
