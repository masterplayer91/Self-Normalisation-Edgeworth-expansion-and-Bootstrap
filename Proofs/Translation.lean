import TensorFactor

open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.GrowingGaussian
open GaussianSymbols (wick)

def translatedKernel (m:ℕ) (t x:ℝ) := wick m (x-t)*exp (t*x-t^2/2)
def translatedMass (I:Set ℝ) (t:ℝ) := ∫x in I,exp (t*x-t^2/2) ∂normal

private theorem wick_slope : ∀m:ℕ, ∀x:ℝ,HasDerivAt (wick m) ((m:ℝ)*wick (m-1) x) x
  | 0, x=>by simpa [wick] using hasDerivAt_const x (1:ℝ)
  | 1, x=>by simpa [wick] using hasDerivAt_id x
  | n+2,x=>by
    have a := ((hasDerivAt_id x).mul (wick_slope (n+1) x)).sub ((wick_slope n x).const_mul ((n:ℝ)+1))
    change HasDerivAt (fun x:ℝ=>x*wick (n+1) x-((n:ℝ)+1)*wick n x) _ x
    convert a using 1
    cases n with
    | zero=>simp [wick];ring
    | succ i=>
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.cast_add,Nat.cast_one,id_eq,one_mul]
      have h : wick (i+2) x=x*wick (i+1) x-((i:ℝ)+1)*wick i x := rfl
      rw [h]; ring

private theorem translated_deriv (m:ℕ) (t x:ℝ) :
    HasDerivAt (fun u=>translatedKernel m u x) (translatedKernel (m+1) t x) t := by
  have a := (wick_slope m (x-t)).comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t))
  have b : HasDerivAt (fun u:ℝ=>u*x-u^2/2) (x-t) t := by
    convert ((hasDerivAt_id t).mul_const x).sub ((hasDerivAt_pow 2 t).div_const 2) using 1; simp
  convert a.mul b.exp using 1
  cases m with
  | zero=>simp [translatedKernel,wick];ring
  | succ m=>
    change ( (x-t)*wick (m+1) (x-t)-((m:ℝ)+1)*wick m (x-t))*_ = _
    simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,zero_sub,mul_neg, mul_one,Function.comp_apply]; ring

private theorem hermite_growth (m:ℕ) (y:ℝ) : |wick m y| ≤ (m.factorial:ℝ)*exp (|y|+1/2) := by
  have lower : 0≤partialNorm m y 1 := by
    induction m with
    | zero=>simp [partialNorm]
    | succ n ih=>
      change 0≤partialNorm n y 1+_
      apply add_nonneg ih; unfold taylorWeight; positivity
  have b := hermite_polynomial_bound m y (by norm_num : (0:ℝ)≤1)
  change partialNorm m y 1 + |wick m y| * taylorWeight m 1 ≤ _ at b
  have r : |wick m y| / (m.factorial:ℝ) ≤ exp (|y|+1/2) := by
    simp [taylorWeight] at b
    calc |wick m y| / (m.factorial:ℝ) = |wick m y| * (m.factorial:ℝ)⁻¹ := div_eq_mul_inv _ _
         _ ≤ _ := by linarith
  rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp r

private theorem ker_bd (m:ℕ) (M:ℝ) {u:ℝ} (hu:|u|≤M) (x:ℝ) :
    ‖translatedKernel m u x‖ ≤ ((m.factorial:ℝ)*exp ((M+1)^2+M+1/2))*quarter x := by
  have hM : 0≤M := (abs_nonneg u).trans hu
  have e1 := (abs_sub x u).trans (add_le_add_left hu _)
  have e2 : u*x ≤ M*|x| := (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  have e3 : (M+1)*|x| ≤ x^2/4+(M+1)^2 := by nlinarith [sq_nonneg (|x|/2-(M+1)),sq_abs x]
  have ed : |x-u|+1/2+(u*x-u^2/2) ≤ (M+1)^2+M+1/2+x^2/4 := by nlinarith [sq_nonneg u]
  simp only [translatedKernel,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),quarter]
  calc
    _ ≤ ((m.factorial:ℝ)*exp (|x-u|+1/2))*exp (u*x-u^2/2) := mul_le_mul_of_nonneg_right (hermite_growth m _) (exp_pos _).le
    _ ≤ _ := by simp only [mul_assoc,←exp_add];exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ed) (by positivity)

private theorem wickContinuous : ∀j:ℕ,Continuous (wick j)
  | 0=>continuous_const
  | 1=>continuous_id
  | j+2=>(continuous_id.mul (wickContinuous (j+1))).sub (continuous_const.mul (wickContinuous j))

private theorem kernel_cont (m:ℕ) (u:ℝ) : Continuous (translatedKernel m u) := by
  exact ((wickContinuous m).comp (continuous_id.sub continuous_const)).mul (by fun_prop)

theorem translatedKernel_integral_deriv (I:Set ℝ) (m:ℕ) (t:ℝ) :
    HasDerivAt (fun u=>∫x in I,translatedKernel m u x ∂normal) (∫x in I,translatedKernel (m+1) t x ∂normal) t := by
  let M := |t|+1
  have hm : |t| ≤ M := by dsimp [M]; linarith
  have bd {u:ℝ} (hu:u∈ball t 1) : |u|≤M := by
    have v := Metric.mem_ball.mp hu
    rw [Real.dist_eq] at v
    have h := abs_add_le (u-t) t
    rw [sub_add_cancel] at h; dsimp [M];linarith
  have ig (j:ℕ) : Integrable (fun x=>((j.factorial:ℝ)*exp ((M+1)^2+M+1/2))*quarter x) (normal.restrict I) :=
    quarter_integrable.restrict.const_mul _
  have base := (ig m).mono' (kernel_cont m t).aestronglyMeasurable (ae_of_all _ (ker_bd m M hm))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=normal.restrict I) (F:=translatedKernel m)
    (F':=translatedKernel (m+1)) (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall fun u=>(kernel_cont m u).aestronglyMeasurable) base
    (kernel_cont (m+1) t).aestronglyMeasurable
    (ae_of_all _ fun x u hu=>ker_bd (m+1) M (bd hu) x) (ig (m+1))
    (ae_of_all _ fun x u _=>translated_deriv m u x)).2

theorem translation_derivative (I:Set ℝ) (m:ℕ) :
    iteratedDeriv m (translatedMass I) = fun t=>∫x in I,translatedKernel m t x ∂normal := by
  induction m with
  | zero=>funext t;simp [translatedMass,translatedKernel,wick]
  | succ m ih=>rw [iteratedDeriv_succ,ih];funext t;exact (translatedKernel_integral_deriv I m t).deriv

/-- Identification with iterated derivatives of the actual translated normal integral. -/
theorem weightedCoefficient_derivative (I:Set ℝ) (t:ℝ) (m:ℕ) :
    weightedCoefficient I t m= |iteratedDeriv m (translatedMass I) 0| * taylorWeight m t := by
  rw [translation_derivative]
  simp [weightedCoefficient,translatedKernel]

theorem translatedMass_gaussian {I:Set ℝ} (hI:MeasurableSet I) (t:ℝ) :
    translatedMass I t=(gaussianReal t 1).real I := by
  have eq (x:ℝ) : gaussianPDFReal 0 1 x*exp (t*x-t^2/2)=gaussianPDFReal t 1 x := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,←exp_add]
    congr 2;ring
  unfold translatedMass
  change (∫x in I,exp (t*x-t^2/2) ∂gaussianReal 0 1)=_
  rw [←integral_indicator hI,integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0),
    measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num) I,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),←integral_indicator hI]
  apply integral_congr_ae; apply ae_of_all;intro x
  by_cases hx : x∈I
  · simp only [indicator_of_mem hx,smul_eq_mul,eq]
  · simp [indicator_of_not_mem hx]

theorem tensor_translation_derivative_bound {p:ℕ} (hp:0<p) (m:ℕ)
    (I:Fin p→Set ℝ) (hI:∀i,MeasurableSet (I i)) :
    let L:=1+log p
    (∑v:Fin p→Fin (m+1) with (∑i,((v i):ℕ))=m,
      ∏i, |iteratedDeriv (v i) (fun t:ℝ=>(gaussianReal t 1).real (I i)) 0| * taylorWeight (v i) (safeRadius L)) ≤
      sqrt (∏i,normal.real (I i))*exp 4 := by
  intro L
  have h:=homogeneous_hermite_factor hp m I hI
  dsimp only at h
  have e (i:Fin p) : (fun t:ℝ=>(gaussianReal t 1).real (I i))=translatedMass (I i) :=
    funext fun t=>(translatedMass_gaussian (hI i) t).symm
  simp_rw [e,←weightedCoefficient_derivative]
  exact h

end SelfNormalized.GrowingGaussian
