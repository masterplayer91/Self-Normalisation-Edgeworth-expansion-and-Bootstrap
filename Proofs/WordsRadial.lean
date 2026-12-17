import RadialCumulant

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.ProjectionDisk
open Specification

def polyLayer {ι:Type*} [Fintype ι] (a:ι→ℂ) (r:ι→ℕ) (d:ℕ) :ℂ := ∑ i,if r i=d then a i else 0
def finitePolynomial {ι:Type*} [Fintype ι] (a:ι→ℂ) (r:ι→ℕ) (z:ℂ) :ℂ := ∑ i,a i*z^(r i)

theorem finitePolynomial_series {ι:Type*} [Fintype ι] (a:ι→ℂ) (r:ι→ℕ) :
   HasFPowerSeriesAt (finitePolynomial a r) (FormalMultilinearSeries.ofScalars ℂ (polyLayer a r)) 0 := by
  classical
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards with z
  let f := fun (i:ι) (j:ℕ)=>if j=r i then a i*z^(r i) else 0
  have hs (i:ι):HasSum (f i) (a i*z^(r i)) := hasSum_ite_eq _ _
  have e:=hasSum_sum (s:=Finset.univ) (fun i _=>hs i)
  simp only [zero_add,finitePolynomial]
  apply e.congr_fun;intro j
  simp only [polyLayer,smul_eq_mul,FormalMultilinearSeries.coeff_ofScalars,Finset.mul_sum,f]
  apply Finset.sum_congr rfl;intro i _
  by_cases h:j=r i
  · simp [h,mul_comm]
  · simp [h,Ne.symm h]

abbrev AllWords (α:Type*) (m:ℕ) := (k:Fin (m+1)) × (Fin k.val→α)
def totalDegree {α:Type*} (r:α→ℕ) {k:ℕ} (w:Fin k→α) := ∑i,r (w i)
def wordValueAt {α:Type*} (a:α→ℂ) {k:ℕ} (w:Fin k→α) :ℂ := (∏i,a (w i))/(k.factorial:ℂ)

theorem finiteExp_words {α:Type*} [Fintype α] (a:α→ℂ) (r:α→ℕ) (m:ℕ) (z:ℂ) :
    (∑k:Fin (m+1),(finitePolynomial a r z)^k.val/(k.val.factorial:ℂ)) =
      finitePolynomial (fun w:AllWords α m=>wordValueAt a w.2) (fun w=>totalDegree r w.2) z := by
  unfold finitePolynomial
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro k _
  rw [show (∑ i,a i*z^r i)^k.val = ∏ _i:Fin k.val, ∑ i,a i*z^r i by simp,Fintype.prod_sum,Finset.sum_div]
  apply Finset.sum_congr rfl;intro w _
  simp only [wordValueAt,totalDegree,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum];ring

theorem finiteCompose_scalar {F G:ℂ→ℂ} {a b:ℕ→ℂ}
    (hF:HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ a) 0)
    (hG:HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ b) (F 0)) :
    HasFPowerSeriesAt (G ∘ F) (FormalMultilinearSeries.ofScalars ℂ (scalarCompose b a)) 0 := by
  have h:=hasFPowerSeriesAt_iff.mp (hG.comp hF)
  apply hasFPowerSeriesAt_iff.mpr
  have eta (x:ℕ→ℂ) : (FormalMultilinearSeries.ofScalars ℂ x).coeff=x := by funext j;exact FormalMultilinearSeries.coeff_ofScalars
  have comp (d:ℕ) : ((FormalMultilinearSeries.ofScalars ℂ b).comp (FormalMultilinearSeries.ofScalars ℂ a)).coeff d = scalarCompose b a d := by
    change (((FormalMultilinearSeries.ofScalars ℂ b).comp (FormalMultilinearSeries.ofScalars ℂ a)) d fun _=>1)=_
    simp only [FormalMultilinearSeries.comp,ContinuousMultilinearMap.sum_apply,FormalMultilinearSeries.compAlongComposition_apply,scalarCompose]
    apply Finset.sum_congr rfl;intro c _
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff,FormalMultilinearSeries.coeff_ofScalars]
    simp only [FormalMultilinearSeries.applyComposition,Function.comp_def,FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars,Finset.prod_const_one,one_smul,smul_eq_mul,mul_one,mul_comm]
  simpa only [comp,FormalMultilinearSeries.coeff_ofScalars] using h

theorem cauchy_from_scalar {f:ℂ→ℂ} {a:ℕ→ℂ} (h:HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0)
    (hE:Differentiable ℂ f) {R:ℝ≥0} (hR:0<R) (d:ℕ) :
    diskCoeff f R d=a d := by
  have eq:=(hE.differentiableOn.hasFPowerSeriesOnBall (c:=(0:ℂ)) hR).hasFPowerSeriesAt.eq_formalMultilinearSeries h
  change (cauchyPowerSeries f 0 R).coeff d=_;rw [eq,FormalMultilinearSeries.coeff_ofScalars]

/-- The homogeneous Taylor coefficient of the exponential of a sum of
positive-grade coordinate monomials is exactly its ordered-word expansion. -/
theorem scalar_ordered_word_layer {α:Type*} [Fintype α] (a:α→ℂ) (r:α→ℕ) (pos:∀i,0<r i)
    {R:ℝ≥0} (hR:0<R) (d:ℕ) :
    diskCoeff (fun z=>Complex.exp (finitePolynomial a r z)) R d =
      polyLayer (fun w:AllWords α d=>wordValueAt a w.2) (fun w=>totalDegree r w.2) d := by
  classical
  let F:=finitePolynomial a r
  let G:=finitePolynomial (fun i:Fin (d+1)=>(i.val.factorial:ℂ)⁻¹) (fun i=>i.val)
  have f0:F 0=0 := by
    unfold F finitePolynomial
    apply Finset.sum_eq_zero;intro i _;simp [zero_pow (pos i).ne']
  have A : HasFPowerSeriesAt Complex.exp (FormalMultilinearSeries.ofScalars ℂ expTaylor) (F 0) := by
    rw [f0];apply hasFPowerSeriesAt_iff.mpr;filter_upwards with z
    rw [zero_add,Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
    simpa only [expTaylor,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,div_eq_mul_inv] using (NormedSpace.expSeries_div_summable ℂ z).hasSum
  have B : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ (polyLayer (fun i:Fin (d+1)=>(i.val.factorial:ℂ)⁻¹) (fun i=>i.val))) (F 0) := by rw [f0];exact finitePolynomial_series _ _
  have fhol:Differentiable ℂ F := by unfold F finitePolynomial;fun_prop
  have ghol:Differentiable ℂ G := by unfold G finitePolynomial;fun_prop
  have h1:=cauchy_from_scalar (finiteCompose_scalar (finitePolynomial_series a r) A) fhol.cexp hR d
  have h2:=cauchy_from_scalar (finiteCompose_scalar (finitePolynomial_series a r) B) (ghol.comp fhol) hR d
  have term (j:ℕ) (jj:j≤d) :
      polyLayer (fun i:Fin (d+1)=>(i.val.factorial:ℂ)⁻¹) (fun i=>i.val) j=expTaylor j := by
    let t:Fin (d+1):=⟨j,by omega⟩
    have eq (i:Fin (d+1)) : (i.val=j) ↔ i=t := by simp only [t,Fin.ext_iff]
    simp [polyLayer,eq,expTaylor,t]
  have ceq : scalarCompose expTaylor (polyLayer a r) d =
       scalarCompose (polyLayer (fun i:Fin (d+1)=>(i.val.factorial:ℂ)⁻¹) (fun i=>i.val)) (polyLayer a r) d := by
    unfold scalarCompose;apply Finset.sum_congr rfl;intro c _;rw [term _ c.length_le]
  have id : G ∘ F = finitePolynomial (fun w:AllWords α d=>wordValueAt a w.2) (fun w=>totalDegree r w.2) := by
    funext z;rw [←finiteExp_words]
    change (∑ i:Fin (d+1),(i.val.factorial:ℂ)⁻¹*(F z)^i.val) = _
    apply Finset.sum_congr rfl;intro i _;dsimp [F];ring
  refine (h1.trans (ceq.trans h2.symm)).trans ?_
  change diskCoeff (G ∘ F) _ _=_
  rw [id]
  exact cauchy_from_scalar (finitePolynomial_series _ _) (by unfold finitePolynomial;fun_prop) hR d

end SelfNormalized.ProjectionDisk
