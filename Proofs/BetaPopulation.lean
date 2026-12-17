import Beta23Law
import FirstOmittedTerm
namespace SelfNormalized.BetaPopulation
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set Beta23Law Specification Experiments
open scoped ENNReal
noncomputable section
def row (p:ℕ):RowLaw p:=⟨Measure.pi (fun _:Fin p=>scalar),inferInstance⟩
theorem ac:scalar ≪ volume := by
 let f:ℝ→ℝ:=fun x=>5*x-2
 have h:QuasiMeasurePreserving f volume volume:=by
   have d:=quasiMeasurePreserving_add_right (volume:Measure ℝ) (-(2:ℝ))
   exact d.comp (quasiMeasurePreserving_smul (volume:Measure ℝ) (by norm_num : (5:ℝ)≠0))
 exact (h.mono_left ((withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous)).absolutelyContinuous

theorem support : ∀ᵐ y ∂scalar, |y|≤3 := by
 unfold scalar
 rw [ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
 apply (withDensity_absolutelyContinuous _ _).ae_le
 filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
 exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem projection (p:ℕ) (j:Fin p):MeasurePreserving (fun y:Vec p=>y j) (row p:Measure _) scalar:=
 by apply PositiveScalar.eval_preserve

theorem moment (p:ℕ) {q:ℝ} (hq:0≤q):momentBound (row p) q (3^q) := by
 intro i
 have e:=projection p i
 have b:∀ᵐ (x:Vec p) ∂(row p:Measure (Vec p)),|x i|^q≤(3:ℝ)^q:=e.quasiMeasurePreserving.ae (support.mono fun y H=>rpow_le_rpow (abs_nonneg y) H hq)
 have h:Integrable (fun x:Vec p=>|x i|^q) (row p:Measure _):=(integrable_const (3^q:ℝ)).mono' ((((measurable_pi_apply i).abs).pow_const q).aestronglyMeasurable)
    (b.mono fun x hx=>by simpa [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) q)] using hx)
 exact ⟨h,by simpa using integral_mono_ae h (integrable_const _) b⟩
private theorem off_diagonal {p:ℕ} (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (mean:(∫x:ℝ,x ∂μ)=0) {i j:Fin p} (ne:i≠j) :
    (∫x:Fin p→ℝ,x i*x j ∂Measure.pi (fun _:Fin p=>μ))=0 := by
  classical
  let F := fun (k:Fin p) (t:ℝ)=>(if i=k then t else 1)*(if j=k then t else 1)
  have prod (x:Fin p→ℝ) : (∏k,F k (x k))=x i*x j := by
    simp only [F,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_univ,if_true]
  letI : MeasureSpace ℝ := ⟨μ⟩
  haveI : IsProbabilityMeasure (volume:Measure ℝ) := inferInstanceAs (IsProbabilityMeasure μ)
  have fact :(∫x:(Fin p→ℝ),∏k,F k (x k) ∂Measure.pi (fun _:Fin p=>μ))=∏k,∫t,F k t ∂μ :=
    integral_fintype_prod_eq_prod (Fin p) (E:=fun _=>ℝ) F
  simp_rw [prod] at fact
  rw [fact]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa [F,ne.symm] using mean

theorem geometry (p:ℕ) : standardRows (row p) ∧ spectralBounds (row p) 1 1 ∧
 (∀i j, (∑k, PositiveScalar.gaussianIdentity i k * PositiveScalar.gaussianIdentity j k)=correl (row p) i j) := by
 have mean0:(∫y:ℝ,y ∂scalar)=0:=by simpa using Beta23Law.mean
 have pre (i:Fin p) (f:ℝ→ℝ) (hf:Measurable f) : (∫x:Vec p,f (x i) ∂(row p:Measure _))=∫x,f x ∂scalar:=by
   have e:=projection p i
   have h:=integral_map (μ:=(row p:Measure _)) e.measurable.aemeasurable hf.aestronglyMeasurable
   rw [e.map_eq] at h;exact h.symm
 have corr(i j:Fin p):correl (row p) i j=if i=j then 1 else 0:=by
   by_cases h:i=j
   · subst j;simp only [if_pos rfl,correl,←pow_two]
     exact (pre i (fun t:ℝ=>t^2) (by fun_prop)).trans Beta23Law.variance
   · rw [if_neg h];exact off_diagonal scalar mean0 h
 refine ⟨fun i=>⟨(pre i id measurable_id).trans mean0,by simp [corr]⟩,fun z=>by simp [corr,mul_ite,ite_mul,pow_two],?_⟩
 intro i j
 simp [PositiveScalar.gaussianIdentity,ite_mul,corr,eq_comm]

end
end SelfNormalized.BetaPopulation
#print axioms SelfNormalized.BetaPopulation.geometry
