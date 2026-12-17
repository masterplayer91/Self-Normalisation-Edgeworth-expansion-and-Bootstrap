import EmpiricalLabelledL1
open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace FourierTransform BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
private theorem heat_integrable {s:ℝ} (hs:0<s) :
    Integrable (fun u:V=>Real.exp (-s*‖u‖^2)) := by
  have h:= (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=V)
    (b:=(s:ℂ)) (by exact_mod_cast hs) 0 (0:V)).norm
  simpa [Complex.norm_exp,←Complex.ofReal_pow] using h


/-- Exact normalization and spatial scaling of the inverse density transform
for a probability law smoothed by variance 2s. -/
theorem heat_fourier_identity (μ:Measure V)[IsProbabilityMeasure μ]{s:ℝ}(hs:0<s)(v:V) :
    𝓕 (fun t:V=>(Real.exp (-s*‖t‖^2):ℂ)*charFun μ t) v =
    (((Real.pi/s)^((Module.finrank ℝ V:ℝ)/2):ℝ):ℂ)*
      (∫y,Real.exp (-‖y-(2*Real.pi) • v‖^2/(4*s)) ∂μ:ℝ):=by
  let x:=(2*Real.pi) • v
  let D:=(Real.pi/s)^((Module.finrank ℝ V:ℝ)/2)
  let w:=fun (y u:V)=>Complex.exp (((⟪y,u⟫:ℝ):ℂ)*Complex.I)
  let heat:=fun u:V=>Real.exp (-s*‖u‖^2)
  let q:=fun y:V=>Real.exp (-‖y-x‖^2/(4*s))
  let J:=fun (y u:V)=>(heat u:ℂ)*w (y-x) u
  have nw (y u:V): ‖w y u‖=1:=by simp [w,Complex.norm_exp]
  have hj (y u:V): ‖J y u‖=heat u:=by
    simp only [J,norm_mul,nw,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<heat u from Real.exp_pos _)]
  have iJ : Integrable (Function.uncurry J) (μ.prod volume):=by
    have lift:Integrable (fun p:V×V=>heat p.2) (μ.prod volume):=by
      rw [integrable_prod_iff (by apply Continuous.aestronglyMeasurable;dsimp [heat];fun_prop)]
      exact ⟨ae_of_all _ (fun _=>heat_integrable hs),integrable_const (μ:=μ) (∫ u:V,‖heat u‖)⟩
    apply lift.mono' _ (ae_of_all _ fun p=>(hj p.1 p.2).le)
    apply Continuous.aestronglyMeasurable;dsimp [J,heat,w];fun_prop
  have at_y (y:V): (∫ u,J y u)=(D:ℂ)*(q y:ℂ) := by
    have K:=GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V:=V) (b:=(s:ℂ))
      (by exact_mod_cast hs) Complex.I (y-x)
    calc
      _=∫ u:V,Complex.exp (-(s:ℂ)*(‖u‖:ℂ)^2+Complex.I*(⟪y-x,u⟫:ℂ)) := by
        apply integral_congr_ae;apply ae_of_all;intro u
        simp only [J,w,heat,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
        rw [←Complex.exp_add,mul_comm Complex.I]
      _=((Real.pi:ℂ)/s)^((Module.finrank ℝ V:ℂ)/2)*Complex.exp (Complex.I^2*(‖y-x‖:ℂ)^2/(4*s)) := K
      _=_ := by
        have pp:0≤Real.pi/s:=by positivity
        dsimp only [D,q];rw [Complex.ofReal_cpow pp,Complex.ofReal_exp,Complex.I_sq]
        push_cast;ring_nf
  have at_u (u:V): (∫ y,J y u ∂μ)=(heat u:ℂ)*w (-x) u*charFun μ u := by
    have eqn (y:V): J y u=((heat u:ℂ)*w (-x) u)*w y u:=by
      dsimp [J,w];rw [mul_assoc,←Complex.exp_add];congr 2;simp [inner_sub_left];ring
    simp_rw [eqn];rw [integral_const_mul];rfl
  have repr : (D:ℂ)*(↑(∫ y,q y ∂μ):ℂ) =
      ∫ u,(heat u:ℂ)*w (-x) u*charFun μ u := by
    rw [←integral_complex_ofReal,←integral_const_mul]
    simp_rw [←at_y]
    rw [integral_integral_swap iJ]
    simp_rw [at_u]

  change 𝓕 (fun t:V=>(heat t:ℂ)*charFun μ t) v=(D:ℂ)*((∫y,q y ∂μ):ℝ)
  rw [repr,Real.fourierIntegral_eq']
  apply integral_congr_ae;filter_upwards with t
  have arg:⟪-x,t⟫ = -2*Real.pi*⟪t,v⟫:=by dsimp [x];rw [inner_neg_left,real_inner_smul_left,real_inner_comm v t];ring
  simp only [smul_eq_mul,w,arg];ring

/-- Exact law of the sum of independent group outputs. -/
def sumGroups {p G:ℕ}(μ:Fin G→Measure (EV p)):Measure (EV p):=
  (Measure.pi μ).map (fun x:Fin G→EV p=>∑i,x i)

instance sumGroupsProb {p G:ℕ}(μ:Fin G→Measure (EV p))[∀i,IsProbabilityMeasure (μ i)]:IsProbabilityMeasure (sumGroups μ):=by
  letI pr:IsProbabilityMeasure (Measure.pi (α:=fun _:Fin G=>EV p) μ):=Measure.pi.instIsProbabilityMeasure _
  exact isProbabilityMeasure_map (by fun_prop:Measurable (fun x:Fin G→EV p=>∑i,x i)).aemeasurable

theorem sumGroups_char {p G:ℕ}(μ:Fin G→Measure (EV p))[∀i,IsProbabilityMeasure (μ i)](t:EV p):
    charFun (sumGroups μ) t=∏i,charFun (μ i) t:=by
  unfold sumGroups;rw [charFun_apply,integral_map (by fun_prop:Measurable (fun x:Fin G→EV p=>∑i,x i)).aemeasurable ((by fun_prop:Continuous (fun x:EV p=>Complex.exp ((⟪x,t⟫:ℂ)*Complex.I)))).aestronglyMeasurable]
  simp_rw [sum_inner]
  change Cramer.phi (Measure.pi μ) (fun x=>∑i,⟪x i,t⟫)=_
  rw [Cramer.independent_phases μ (fun _ y=>⟪y,t⟫)]
  rfl

/-- For groups with equal noise allocation the transform in labelled_L1 is
the actual heat kernel mixture on the original sum, with the exact constants. -/
theorem labelled_heat {p G:ℕ}(μ:Fin G→Measure (EV p))[∀i,IsProbabilityMeasure (μ i)]
    {σ:ℝ}(σp:0<σ)(Gpos:0<G)(v:EV p):
    let s:=(G:ℝ)*σ^2/2
    𝓕 (fun t:EV p=>∏i,charFun (noised (μ i) σ) t) v=
     (((Real.pi/s)^((p:ℝ)/2):ℝ):ℂ)*
       (∫ y,Real.exp (-‖y-(2*Real.pi) • v‖^2/(4*s)) ∂sumGroups μ:ℝ):=by
  intro s
  have sp:0<s:=by dsimp [s];positivity
  have symb(t:EV p):(∏i,charFun (noised (μ i) σ) t)=(Real.exp (-s*‖t‖^2):ℂ)*charFun (sumGroups μ) t:=by
    simp_rw [noised_transform,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [sumGroups_char,mul_comm,←Complex.exp_nat_mul,Complex.ofReal_exp];congr 2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos σp];dsimp [s];push_cast;ring
  simp_rw [symb]
  simpa [EV] using (heat_fourier_identity (sumGroups μ) sp v)

end SelfNormalized.EmpiricalOrdinary
