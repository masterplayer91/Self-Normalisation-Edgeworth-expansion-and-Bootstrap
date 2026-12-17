import DataSymbol

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.ProjectionDisk

/-- Finite ordered composition of Taylor coefficients.  Every block has strictly
positive degree, including when the raw input series has a nonzero constant. -/
def scalarCompose (outer inner:ℕ→ℂ) (d:ℕ) : ℂ :=
  ∑ c:Composition d,outer c.length * ∏ i,inner (c.blocksFun i)

private theorem analytic_comp_coeff (q p:FormalMultilinearSeries ℂ ℂ ℂ) (d:ℕ) :
    (q.comp p).coeff d = scalarCompose q.coeff p.coeff d := by
  change ((q.comp p) d fun _=>1)=_
  simp only [FormalMultilinearSeries.comp,ContinuousMultilinearMap.sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply,scalarCompose]
  apply Finset.sum_congr rfl;intro c _
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
  simp only [FormalMultilinearSeries.applyComposition,FormalMultilinearSeries.coeff,Function.comp_def,smul_eq_mul]
  rw [mul_comm]
  rfl

def logTaylor (r:ℕ) :ℂ := (-1)^(r+1)/(r:ℂ)
def expTaylor (r:ℕ) :ℂ := (r.factorial:ℂ)⁻¹

private theorem analytic_log_at_one :
    HasFPowerSeriesAt Complex.log (FormalMultilinearSeries.ofScalars ℂ logTaylor) (1:ℂ) := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  have eq:=Complex.hasSum_taylorSeries_log (show ‖z‖<1 by simpa using hz)
  apply eq.congr_fun;intro n
  simp only [logTaylor,smul_eq_mul,FormalMultilinearSeries.coeff_ofScalars];ring

private theorem analytic_exp_at_zero :
    HasFPowerSeriesAt Complex.exp (FormalMultilinearSeries.ofScalars ℂ expTaylor) (0:ℂ) := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards with z
  rw [zero_add,Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  simpa only [expTaylor,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,div_eq_mul_inv] using
    (NormedSpace.expSeries_div_summable ℂ z).hasSum

/-- Algebraic scalar coefficient of exp(n log E exp(tA+t²B) -t²G/2). -/
def iidCumulantCoefficient (n:ℕ) (G:ℂ) (row:ℕ→ℂ) :=
  scalarCompose expTaylor (fun j=>(n:ℂ)*scalarCompose logTaylor row j - if j=2 then G/2 else 0)

theorem iid_log_germ {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (n:ℕ)
    (A B:Ω→ℂ) (ha:Measurable A) (hb:Measurable B) (K:ℝ) (hk:0≤K)
    (bd:∀ᵐ x ∂μ,‖A x‖≤K ∧ ‖B x‖≤K) (G:ℂ) :
    let F := fun t:ℂ=>∫x,Complex.exp (t*A x+t^2*B x) ∂μ
    normalizedKernel μ n A B G =ᶠ[𝓝 0] fun z=>Complex.exp ((n:ℂ)*Complex.log (F z)-z^2*G/2) := by
  intro F
  have f0 : F 0=1 := by simp [F]
  have cont := (quadratic_row_entire μ A B ha hb K hk bd).continuous.continuousAt (x:=0)
  have nz : ∀ᶠ z:ℂ in 𝓝 0,F z≠0 := cont.eventually_ne (by simpa [F] using (one_ne_zero: (1:ℂ)≠0))
  filter_upwards [nz] with z h
  rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_log h]
  exact mul_comm ..

/-- The analytic polynomial computed on the finite iid sample is exactly
the degree-by-degree exponentiated cumulant polynomial of the single row.
The result is finite at every degree and includes the true Gaussian subtraction. -/
theorem iid_homogeneous_cumulant {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (A B : Ω → ℂ)
    (ha : Measurable A) (hb : Measurable B) (K : ℝ) (hK : 0 ≤ K)
    (bd : ∀ x, ‖A x‖ ≤ K ∧ ‖B x‖ ≤ K) (G : ℂ) (d:ℕ) :
    markedRowCoefficient (Measure.pi fun _ : Fin n => μ) (fun x => ∑ i,A (x i))
      (fun x => (∑ i,B (x i))-G/2) d =
      iidCumulantCoefficient n G (markedRowCoefficient μ A B) d := by
  let F:=fun t:ℂ=>∫x,Complex.exp (t*A x+t^2*B x) ∂μ
  let row:=markedRowCoefficient μ A B
  let P:=FormalMultilinearSeries.ofScalars ℂ row
  let L:=(FormalMultilinearSeries.ofScalars ℂ logTaylor).comp P
  let H:=fun t:ℂ=>(n:ℂ)*Complex.log (F t)-t^2*G/2
  let r:=fun j=>(n:ℂ)*L.coeff j - if j=2 then G/2 else 0
  let R:=FormalMultilinearSeries.ofScalars ℂ r
  have f0:F 0=1 := by simp [F]
  have h0:H 0=0 := by simp [H,f0]
  have hf:HasFPowerSeriesAt F P 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards with z
    simpa only [F,P,row,zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul] using
      row_generating_hasSum μ A B ha hb K hK (ae_of_all _ bd) z
  have hl:HasFPowerSeriesAt (fun z=>Complex.log (F z)) L 0 :=
    (show HasFPowerSeriesAt Complex.log _ (F 0) by rw [f0];exact analytic_log_at_one).comp hf
  have hH:HasFPowerSeriesAt H R 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [hasFPowerSeriesAt_iff.mp hl] with z hz
    have sing : HasSum (fun j:ℕ=>if j=2 then z^2*G/2 else 0) (z^2*G/2) := hasSum_ite_eq _ _
    simp only [zero_add] at hz
    have a := (hz.mul_left (n:ℂ)).sub sing
    simp only [H,zero_add]
    apply a.congr_fun
    intro j
    by_cases h:j=2 <;> simp [h,R,r,smul_eq_mul,FormalMultilinearSeries.coeff_ofScalars] <;> ring
  have he:HasFPowerSeriesAt (fun z=>Complex.exp (H z)) ((FormalMultilinearSeries.ofScalars ℂ expTaylor).comp R) 0 :=
    (show HasFPowerSeriesAt Complex.exp _ (H 0) by rw [h0];exact analytic_exp_at_zero).comp hH
  have e:=he.congr (iid_log_germ μ n A B ha hb K hK (ae_of_all _ bd) G).symm
  have nrm : Differentiable ℂ (normalizedKernel μ n A B G) := by
    unfold normalizedKernel phase
    apply Differentiable.mul
    · fun_prop
    · exact (quadratic_row_entire μ A B ha hb K hK (ae_of_all _ bd)).pow _
  have eq:= (nrm.differentiableOn.hasFPowerSeriesOnBall (c:=(0:ℂ)) (show 0<(1:ℝ≥0) by norm_num)).hasFPowerSeriesAt.eq_formalMultilinearSeries e
  have val:=congrArg (fun S:FormalMultilinearSeries ℂ ℂ ℂ=>S.coeff d) eq
  rw [←normalized_cauchy_coefficient μ n A B ha hb K hK bd G (R:=(1:ℝ≥0)) (by norm_num)]
  change (cauchyPowerSeries (normalizedKernel μ n A B G) 0 1).coeff d=_
  refine val.trans ?_
  have eta (x:ℕ→ℂ) : (FormalMultilinearSeries.ofScalars ℂ x).coeff=x := by
    funext j;exact FormalMultilinearSeries.coeff_ofScalars
  simp only [analytic_comp_coeff,eta,R,r,L,P,row,iidCumulantCoefficient]

/-- The finite log-polynomial, without its identically zero constant term. -/
def sampleLogPolynomial (n m:ℕ) (G:ℂ) (row:ℕ→ℂ) (z:ℂ) :=
  ∑ j∈Finset.Icc 1 m,z^j*((n:ℂ)*scalarCompose logTaylor row j - if j=2 then G/2 else 0)

/-- Computing the first m coefficients of the exponential requires only the
first m coefficients of the row logarithm, even for nonsymmetric inputs.
The Cauchy coefficient may be taken on any positive radius. -/
theorem iid_finite_log_polynomial {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n m : ℕ) (A B : Ω → ℂ)
    (ha : Measurable A) (hb : Measurable B) (K : ℝ) (hK : 0 ≤ K)
    (bd : ∀ x, ‖A x‖ ≤ K ∧ ‖B x‖ ≤ K) (G : ℂ) {d:ℕ} (dm:d≤m) {R:ℝ≥0} (hR:0<R) :
    markedRowCoefficient (Measure.pi fun _ : Fin n => μ) (fun x => ∑ i,A (x i))
      (fun x => (∑ i,B (x i))-G/2) d =
      diskCoeff (fun z=>Complex.exp (sampleLogPolynomial n m G (markedRowCoefficient μ A B) z)) R d := by
  let row:=markedRowCoefficient μ A B
  let r:=fun j=>(n:ℂ)*scalarCompose logTaylor row j - if j=2 then G/2 else 0
  let v:=fun j=>if j∈Finset.Icc 1 m then r j else 0
  let H:=sampleLogPolynomial n m G row
  let P:=FormalMultilinearSeries.ofScalars ℂ v
  have h0:H 0=0 := by
    unfold H sampleLogPolynomial
    apply Finset.sum_eq_zero;intro j hj
    have jj:j≠0:=by have:1≤j:=(Finset.mem_Icc.mp hj).1;omega
    simp [zero_pow jj]
  have hp : HasFPowerSeriesAt H P 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards with z
    simp only [zero_add,H,sampleLogPolynomial,P,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul]
    have hs:=hasSum_sum_of_ne_finset_zero (s:=Finset.Icc 1 m)
      (f:=fun j=>z^j*v j) (fun j hj=>by simp only [v,if_neg hj,mul_zero])
    convert hs using 1
    apply Finset.sum_congr rfl;intro j hj;simp only [v,if_pos hj,r]
  have he:HasFPowerSeriesAt (fun z=>Complex.exp (H z)) ((FormalMultilinearSeries.ofScalars ℂ expTaylor).comp P) 0 :=
    (show HasFPowerSeriesAt Complex.exp _ (H 0) by rw [h0];exact analytic_exp_at_zero).comp hp
  have hd:Differentiable ℂ (fun z=>Complex.exp (H z)) := by
    apply Differentiable.cexp
    unfold H sampleLogPolynomial
    apply Differentiable.sum;intro i _;fun_prop
  have eq:=(hd.differentiableOn.hasFPowerSeriesOnBall (c:=(0:ℂ)) hR).hasFPowerSeriesAt.eq_formalMultilinearSeries he
  rw [iid_homogeneous_cumulant μ n A B ha hb K hK bd G]
  change scalarCompose expTaylor r d = (cauchyPowerSeries (fun z=>Complex.exp (H z)) 0 R).coeff d
  rw [eq,analytic_comp_coeff]
  have eta (x:ℕ→ℂ) : (FormalMultilinearSeries.ofScalars ℂ x).coeff=x := by funext j;exact FormalMultilinearSeries.coeff_ofScalars
  rw [eta,show P.coeff=v from eta _]
  apply Finset.sum_congr rfl;intro u _
  congr 1;apply Finset.prod_congr rfl;intro i _
  simp only [v,if_pos (Finset.mem_Icc.mpr ⟨u.one_le_blocksFun i,(u.blocksFun_le i).trans dm⟩)]
end SelfNormalized.ProjectionDisk
