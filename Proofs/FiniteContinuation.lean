import HeldOutEmpirical
open MeasureTheory Real Set Finset
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
variable {S W:Type*}[NormedAddCommGroup S][NormedSpace ℝ S][MeasurableSpace W][Fintype W][MeasurableSingletonClass W]

/-- Finite frozen labels may control every offset, threshold and matrix separately.
Averaging their actual continuations preserves the error and all derivative bounds. -/
theorem average_continuation (μ:Measure W)[IsProbabilityMeasure μ](r:ℕ)(R H:W→S→ℝ)(K D:ℝ)
    (prob:∀w s,0≤H w s ∧ H w s≤1)(sm:∀w,ContDiff ℝ r (H w))
    (bd:∀w s (i:ℕ),i≤r→‖iteratedFDeriv ℝ i (H w) s‖≤K)
    (cl:∀w s,|R w s-H w s|≤D):
    let F:=fun s=>∫w,H w s ∂μ
    (∀s,0≤F s ∧ F s≤1) ∧ ContDiff ℝ r F ∧ (∀s (i:ℕ),i≤r→‖iteratedFDeriv ℝ i F s‖≤K) ∧
    ∀s,|(∫w,R w s ∂μ)-F s|≤D:=by
  classical
  intro F
  let wt:=fun w:W=>μ.real {w}
  have wp(w):0≤wt w:=measureReal_nonneg
  have total:∑w,wt w=1:=by simpa [wt] using (integral_fintype (μ:=μ) (fun _:W=>(1:ℝ)) (integrable_const _)).symm
  have eqn:F=fun s=>∑w,wt w • H w s:=funext (fun s=>integral_fintype _ Integrable.of_finite)
  have ind(w):ContDiff ℝ r (fun s=>wt w • H w s):=contDiff_const.smul (sm w)
  refine ⟨?_,?_,?_,?_⟩
  · intro s
    refine ⟨integral_nonneg (fun w=>(prob w s).1),?_⟩
    calc F s≤∫_w:W,(1:ℝ) ∂μ:=integral_mono Integrable.of_finite (integrable_const _) (fun w=>(prob w s).2)
         _=1:=by simp
  · rw [eqn];exact ContDiff.sum (fun w _=>ind w)
  · intro s i ir;rw [eqn]
    have e:=congrFun (iteratedFDeriv_sum (u:=univ) (f:=fun w s=>wt w • H w s) (fun w _=>(ind w).of_le (by exact_mod_cast ir))) s
    change iteratedFDeriv ℝ i (fun s=>∑w,wt w • H w s) s=(∑w,iteratedFDeriv ℝ i (fun s=>wt w • H w s)) s at e
    rw [e];simp only [Finset.sum_apply]
    apply (norm_sum_le _ _).trans
    calc _≤∑w,wt w*K:=by
          apply sum_le_sum;intro w _
          rw [iteratedFDeriv_const_smul_apply' ((sm w).of_le (by exact_mod_cast ir)).contDiffAt]
          have sb:=norm_smul (wt w) (iteratedFDeriv ℝ i (H w) s)
          rw [Real.norm_eq_abs,abs_of_nonneg (wp w)] at sb
          exact sb.le.trans (mul_le_mul_of_nonneg_left (bd w s i ir) (wp w))
         _=K:=by rw [←sum_mul,total,one_mul]
  · intro s
    change |(∫w,R w s ∂μ)-∫w,H w s ∂μ|≤D
    rw [←integral_sub Integrable.of_finite Integrable.of_finite,←Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun w=>R w s-H w s) (C:=D)
        (ae_of_all _ fun w=>by rw [Real.norm_eq_abs];exact cl w s)
end SelfNormalized.EmpiricalOrdinary.AnyBand
