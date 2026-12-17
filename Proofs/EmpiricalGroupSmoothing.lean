import EmpiricalGroupMoment
open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open PositiveScalar
abbrev EV (p:ℕ):=EuclideanSpace ℝ (Fin p)

def noised {p:ℕ}(ν:Measure (EV p))(σ:ℝ):Measure (EV p):=
  (ν.prod (gaussianVec p)).map (fun (z:EV p×EV p)=>z.1+σ • z.2)

/-- Gaussian smoothing of the actual blocked law, including Gaussian scales
depending on n. This is the exact characteristic function. -/
theorem noised_transform {p:ℕ}(ν:Measure (EV p))[IsProbabilityMeasure ν](σ:ℝ)(v:EV p):
    charFun (noised ν σ) v=charFun ν v*Complex.exp (-(‖σ • v‖:ℂ)^2/2):=by
  let w:=fun z t:EV p=>Complex.exp ((⟪z,t⟫:ℂ)*Complex.I)
  have cont(t):Continuous (fun z:EV p=>w z t):=by unfold w;fun_prop
  unfold noised
  rw [charFun_apply,integral_map (by fun_prop:Measurable (fun z:EV p×EV p=>z.1+σ • z.2)).aemeasurable (cont _).aestronglyMeasurable]
  have pt(z:EV p×EV p):w (z.1+σ • z.2) v=w z.1 v*w z.2 (σ • v):=by
    unfold w;rw [inner_add_left,real_inner_smul_left,real_inner_smul_right]
    push_cast;rw [add_mul,Complex.exp_add]
  change (∫z:EV p×EV p,w (z.1+σ • z.2) v ∂ν.prod (gaussianVec p))=_
  simp_rw [pt];rw [integral_prod_mul (fun y=>w y v) (fun y=>w y (σ • v))]
  change charFun ν v*charFun (gaussianVec p) (σ • v)=_
  rw [gaussianVec_charFun]

instance groupProbability {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][MeasurableSpace V][BorelSpace V][SecondCountableTopology V]
    (μ:Measure V)[IsProbabilityMeasure μ](m:ℕ)(h:ℝ):IsProbabilityMeasure
    ((Measure.pi (fun _:Fin m=>μ)).map (fun x=>h • ∑i,x i)):=isProbabilityMeasure_map (by fun_prop:Measurable (fun x:Fin m→V=>h • ∑i,x i)).aemeasurable

theorem noised_group_envelope {p m:ℕ}(μ:Measure (EV p))[IsProbabilityMeasure μ](hm:0<m)
    {h b D ρ:ℝ}(hp:0<h)(hb:0<b)(hD:2*b≤D)(rp:0≤ρ)(rr:ρ<1)
    (gap:∀w:EV p,b≤‖w‖→‖w‖≤D→‖charFun μ w‖≤ρ)
    (σ:ℝ)(v:EV p):
    let c:=(1-ρ^2)/(8*b^2)
    ‖charFun (noised (groupLaw μ m h) σ) v‖≤
      exp (-(σ^2*‖v‖^2)/2)*(if h*‖v‖≤D then exp (-c*(m:ℝ)*min (h^2*‖v‖^2) (b^2)) else 1):=by
  intro c
  letI pg:IsProbabilityMeasure (groupLaw μ m h):=groupProbability μ m h
  have idt:‖Complex.exp (-(‖σ • v‖:ℂ)^2/2)‖=Real.exp (-(σ^2*‖v‖^2)/2):=by
    rw [norm_smul,Real.norm_eq_abs,Complex.norm_exp];congr 1
    rw [show -(↑(|σ| *‖v‖):ℂ)^2/2= ((-((|σ| *‖v‖)^2)/2:ℝ):ℂ) by push_cast <;> rfl]
    rw [Complex.ofReal_re,mul_pow,sq_abs]
  rw [noised_transform,norm_mul,idt,mul_comm]
  by_cases inb:h*‖v‖≤D
  · rw [if_pos inb]
    exact mul_le_mul_of_nonneg_left (group_finite_band μ hm hp hb hD rp rr gap v inb) (exp_pos _).le
  · rw [if_neg inb]
    have z:‖charFun (groupLaw μ m h) v‖≤1:=by simpa using norm_charFun_le (μ:=groupLaw μ m h) v
    exact mul_le_mul_of_nonneg_left z (exp_pos _).le

end SelfNormalized.EmpiricalOrdinary
