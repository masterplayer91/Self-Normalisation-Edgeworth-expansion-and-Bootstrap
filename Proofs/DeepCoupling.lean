import EmpiricalDensityLaw
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped ENNReal RealInnerProductSpace FourierTransform
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open PositiveScalar

/-- Exact equality of the vector-valued smoothed group law and one Gaussian
perturbation of the unregularized group sum. -/
theorem group_gaussian_coupling {p G:ℕ}(laws:Fin G→Measure (EV p))[∀i,IsProbabilityMeasure (laws i)]
    (σ:ℝ)(sp:0≤σ):
    sumGroups (fun i=>noised (laws i) σ)=noised (sumGroups laws) (Real.sqrt G*σ):=by
  letI(i:Fin G):IsProbabilityMeasure (noised (laws i) σ):=isProbabilityMeasure_map (by fun_prop:Measurable (fun z:EV p×EV p=>z.1+σ • z.2)).aemeasurable
  letI:IsProbabilityMeasure (noised (sumGroups laws) (Real.sqrt G*σ)):=isProbabilityMeasure_map (by fun_prop:Measurable (fun z:EV p×EV p=>z.1+(Real.sqrt G*σ) • z.2)).aemeasurable
  apply Measure.ext_of_charFun;funext t
  rw [sumGroups_char,noised_transform,sumGroups_char]
  simp_rw [noised_transform,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Complex.exp_nat_mul]
  congr 2
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg sp,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have sq:((Real.sqrt G:ℝ):ℂ)^2=(((G:ℕ):ℝ):ℂ):=by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg G)
  push_cast;ring_nf at sq ⊢;rw [sq];push_cast;ring

/-- The Gaussian truncation costs any prescribed integral inverse power of
n. Only the auxiliary Gaussian law enters its constant. -/
theorem gaussian_cut_tail (p j n:ℕ)[NeZero p](np:0<n): (gaussianVec p).real {z:EV p|(n:ℝ)<‖z‖} ≤
    (∫ z:EV p,‖z‖^j ∂gaussianVec p)/(n:ℝ)^j:=by
  let law:=gaussianVec p
  have hn:0<(n:ℝ)^j:=by positivity
  have mark:=mul_meas_ge_le_integral_of_nonneg (μ:=law) (f:=fun z:EV p=>‖z‖^j)
     (ae_of_all _ fun z=>pow_nonneg (norm_nonneg z) j) (gaussianEuclidMoment (p:=p) j) ((n:ℝ)^j)
  have inc : {z:EV p | (n:ℝ)<‖z‖}⊆{z:EV p|(n:ℝ)^j≤‖z‖^j}:=by
    intro z hz;change (n:ℝ)<‖z‖ at hz;change (n:ℝ)^j≤‖z‖^j;exact pow_le_pow_left₀ (Nat.cast_nonneg n) hz.le j
  apply (measureReal_mono (μ:=gaussianVec p) inc).trans
  exact (le_div_iff₀ hn).mpr (by simpa only [mul_comm] using mark)

theorem scaled_noisy_event {p:ℕ}(μ:Measure (EV p))[IsProbabilityMeasure μ]
    (σ c:ℝ)(A:Set (EV p))(ma:MeasurableSet A):
    ((noised μ σ).map (fun y=>c • y)).real A=(μ.prod (gaussianVec p)).real {z | c • (z.1+σ • z.2)∈A}:=by
  change (((μ.prod (gaussianVec p)).map (fun z:EV p×EV p=>z.1+σ • z.2)).map (fun y=>c • y)).real A=_
  simp only [measureReal_def]
  rw [Measure.map_apply (by fun_prop:Measurable (fun y:EV p=>c • y)) ma,Measure.map_apply (by fun_prop:Measurable (fun z:EV p×EV p=>z.1+σ • z.2)) ((by fun_prop:Measurable (fun y:EV p=>c • y)) ma)]
  rfl

theorem scaled_raw_event {p:ℕ}(μ:Measure (EV p))[IsProbabilityMeasure μ]
    (c:ℝ)(A:Set (EV p))(ma:MeasurableSet A):
    (μ.map (fun y=>c • y)).real A=(μ.prod (gaussianVec p)).real {z | c • z.1∈A}:=by
  let m:EV p→EV p:=fun y=>c • y
  have mm:Measurable m:=by dsimp [m];fun_prop
  have fst:MeasurePreserving Prod.fst (μ.prod (gaussianVec p)) μ:=⟨measurable_fst,by simp⟩
  change (μ.map m).real A=_
  rw [measureReal_def,Measure.map_apply mm ma]
  have ef:=congrArg (fun law:Measure (EV p)=>law (m ⁻¹' A)) fst.map_eq
  simp only [Measure.map_apply measurable_fst (mm ma)] at ef
  exact congrArg ENNReal.toReal ef.symm
end SelfNormalized.EmpiricalOrdinary.AnyBand
