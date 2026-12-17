import Self_Normalized_Bootstrap
open MeasureTheory Real Set
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.IidTilt
open SelfNormalized.CutProjection

/-- Product Radon--Nikodym formula on the actual observation space. -/
theorem product_density {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (f:Ω→ℝ) (_fm:Measurable f) (fi:Integrable f μ) (fn:∀x,0≤f x)
    [IsProbabilityMeasure (μ.withDensity (fun x=>ENNReal.ofReal (f x)))] (m:ℕ) :
    Measure.pi (fun _ : Fin m=>μ.withDensity (fun x=>ENNReal.ofReal (f x)))=
      (Measure.pi (fun _ : Fin m=>μ)).withDensity (fun x=>ENNReal.ofReal (∏ i,f (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  let ms := fun i : Fin m => (⟨μ.restrict (s i)⟩:MeasureSpace Ω)
  have ip : Integrable (fun x:Fin m→Ω=>∏ i,f (x i)) (Measure.pi fun i=>μ.restrict (s i)) :=
    @Integrable.fintype_prod_dep ℝ _ (Fin m) _ (fun _=>Ω) (fun _=>f) ms
      (fun i=>inferInstanceAs (SigmaFinite (μ.restrict (s i)))) fun _=>fi.integrableOn
  have eqp := @integral_fintype_prod_eq_prod ℝ _ (Fin m) _ (fun _=>Ω) (fun _=>f) ms
      (fun i=>inferInstanceAs (SigmaFinite (μ.restrict (s i))))
  change (∫ x,∏ i,f (x i) ∂(Measure.pi fun i=>μ.restrict (s i)))=∏ i,∫ x in s i,f x ∂μ at eqp
  rw [←ofReal_integral_eq_lintegral_ofReal ip (ae_of_all _ fun x=>Finset.prod_nonneg fun i _=>fn (x i)),eqp,
    ENNReal.ofReal_prod_of_nonneg (fun i _=>integral_nonneg (fun x=>fn x))]
  apply Finset.prod_congr rfl;intro i _
  rw [withDensity_apply _ (hs i),←ofReal_integral_eq_lintegral_ofReal fi.restrict (ae_of_all _ fn)]

/-- After multiplying by the inverse likelihood on any event, the tilted product law
recovers the original product law with its exact normalizing factor. -/
theorem restore_density {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (θ:Ω→ℝ) (tm:Measurable θ) {C:ℝ} (cp:0≤C) (bound:∀x,|θ x|≤C) (m:ℕ) (u:ℝ) :
    let Z:=∫ x,exp (θ x) ∂μ
    let ν:=μ.withDensity (fun x=>ENNReal.ofReal (likelihood μ θ x))
    (Measure.pi (fun _:Fin m=>ν)).withDensity (fun x=>ENNReal.ofReal (exp (u-∑ i,θ (x i)))) =
      ENNReal.ofReal (exp u / Z^m) • Measure.pi (fun _ : Fin m=>μ) := by
  intro Z ν
  obtain ⟨fm,fi,fn,pν,_⟩:=normalized_tilt μ θ tm C cp bound
  letI := pν
  have zi : Integrable (fun x=>exp (θ x)) μ := (integrable_const (μ:=μ) (exp C)).mono' tm.exp.aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (abs_le.mp (bound x)).2)
  have zp : 0<Z := integral_exp_pos zi
  have hP : Measurable (fun x:Fin m→Ω=>ENNReal.ofReal (∏ i,likelihood μ θ (x i))) :=
    (Finset.measurable_prod _ (fun i _=>fm.comp (measurable_pi_apply i))).ennreal_ofReal
  have hQ : Measurable (fun x:Fin m→Ω=>ENNReal.ofReal (exp (u-∑ i,θ (x i)))) :=
    (measurable_const.sub (Finset.measurable_sum _ (fun i _=>tm.comp (measurable_pi_apply i)))).exp.ennreal_ofReal
  dsimp only [ν];rw [product_density μ (likelihood μ θ) fm fi fn m,←withDensity_mul _ hP hQ,←withDensity_const]
  congr 1;funext x
  simp only [Pi.mul_apply]
  rw [←ENNReal.ofReal_mul (Finset.prod_nonneg fun i _=>fn (x i))]
  apply congrArg ENNReal.ofReal
  simp only [likelihood,Finset.prod_div_distrib,←Real.exp_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin,exp_sub]
  change exp (∑ i,θ (x i))/Z^m*(exp u/exp (∑ i,θ (x i)))=exp u/Z^m
  field_simp;ring

/-- The actual tilted iid array decomposes into independent blocks of any two sizes. -/
theorem split_halves {Ω:Type*} [MeasurableSpace Ω] (ν:Measure Ω) [IsProbabilityMeasure ν] (m k:ℕ) :
    MeasurePreserving ((MeasurableEquiv.sumPiEquivProdPi (fun _:Fin m ⊕ Fin k=>Ω)) ∘
      (MeasurableEquiv.piCongrLeft (fun _:Fin (m+k)=>Ω) finSumFinEquiv).symm)
      (Measure.pi (fun _:Fin (m+k)=>ν))
      ((Measure.pi (fun _:Fin m=>ν)).prod (Measure.pi (fun _:Fin k=>ν))) :=
  (measurePreserving_sumPiEquivProdPi (fun _:Fin m ⊕ Fin k=>ν)).comp
    (measurePreserving_piCongrLeft (fun _:Fin (m+k)=>ν) finSumFinEquiv).symm

/-- Exact second-source normalization for any tilted block and either real sign. -/
theorem block_mgf {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (θ:Ω→ℝ) (tm:Measurable θ) {C:ℝ} (cp:0≤C) (bound:∀x,|θ x|≤C) (m:ℕ) (g:Ω→ℝ) :
    let Z:=∫ x,exp (θ x) ∂μ
    let ν:=μ.withDensity (fun x=>ENNReal.ofReal (likelihood μ θ x))
    (∫ x,exp (∑ i, g (x i)) ∂(Measure.pi (fun _:Fin m=>ν)))=
      ((∫ x,exp (θ x+g x) ∂μ)/Z)^m := by
  intro Z ν
  obtain ⟨fm,_fi,fn,pν,_⟩:=normalized_tilt μ θ tm C cp bound
  letI := pν
  have one : (∫ x,exp (g x) ∂ν)=(∫ x,exp (θ x+g x) ∂μ)/Z := by
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_toReal_smul fm.ennreal_ofReal
      (ae_of_all μ fun _=>ENNReal.ofReal_lt_top),←integral_div]
    apply integral_congr_ae;apply ae_of_all;intro x
    change (ENNReal.ofReal (likelihood μ θ x)).toReal • exp (g x) = exp (θ x+g x)/Z
    rw [ENNReal.toReal_ofReal (fn x),smul_eq_mul,exp_add]
    unfold likelihood;ring
  letI : MeasureSpace Ω := ⟨ν⟩
  letI : IsProbabilityMeasure (volume : Measure Ω) := inferInstanceAs (IsProbabilityMeasure ν)
  simp only [Real.exp_sum]
  rw [←one]
  simpa only [Fintype.card_fin] using integral_fintype_prod_eq_pow (Fin m) (fun x=>exp (g x))

end SelfNormalized.IidTilt
end
