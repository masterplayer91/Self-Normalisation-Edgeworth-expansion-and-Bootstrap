import CompactNoiseLaw
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary

def addNoise {p:ℕ}(ν Q:Measure (EV p))(σ:ℝ):Measure (EV p):=
  (ν.prod Q).map (fun z:EV p×EV p=>z.1+σ • z.2)

instance {p:ℕ}(ν Q:Measure (EV p))[IsProbabilityMeasure ν][IsProbabilityMeasure Q](σ:ℝ):
    IsProbabilityMeasure (addNoise ν Q σ):=isProbabilityMeasure_map (by fun_prop:Measurable (fun z:EV p×EV p=>z.1+σ • z.2)).aemeasurable

theorem addNoise_transform {p:ℕ}(ν Q:Measure (EV p))[IsProbabilityMeasure ν][IsProbabilityMeasure Q](σ:ℝ)(v:EV p):
    charFun (addNoise ν Q σ) v=charFun ν v*charFun Q (σ • v):=by
  let w:=fun z t:EV p=>Complex.exp ((⟪z,t⟫:ℂ)*Complex.I)
  have cont(t):Continuous (fun z:EV p=>w z t):=by unfold w;fun_prop
  unfold addNoise
  rw [charFun_apply,integral_map (by fun_prop:Measurable (fun z:EV p×EV p=>z.1+σ • z.2)).aemeasurable (cont _).aestronglyMeasurable]
  have pt(z:EV p×EV p):w (z.1+σ • z.2) v=w z.1 v*w z.2 (σ • v):=by
    unfold w;rw [inner_add_left,real_inner_smul_left,real_inner_smul_right]
    push_cast;rw [add_mul,Complex.exp_add]
  change (∫z:EV p×EV p,w (z.1+σ • z.2) v ∂ν.prod Q)=_
  simp_rw [pt];rw [integral_prod_mul (fun y=>w y v) (fun y=>w y (σ • v))]
  rfl

/-- No high-frequency Cramér condition: the original group law only needs
low-frequency damping in the fixed annulus [b,2b]. The noise has scale h times
a fixed constant. The resulting actual group law has a Gaussian envelope on all frequencies. -/
theorem compact_group_envelope {p m:ℕ}(μ:Measure (EV p))[IsProbabilityMeasure μ](hm:0<m)
    {h b ρ α:ℝ}(hp:0<h)(bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(portion:α≤(m:ℝ)*h^2)
    (gap:∀u:EV p,b≤‖u‖→‖u‖≤2*b→‖charFun μ u‖≤ρ)(v:EV p):
    let σ:=4*Real.pi*h/b
    let c:=(1-ρ^2)/(8*b^2)
    ‖charFun (addNoise (groupLaw μ m h) (compactNoise p) σ) v‖≤exp (-(c*α/4)*‖v‖^2):=by
  intro σ c
  letI:IsProbabilityMeasure (groupLaw μ m h):=groupProbability μ m h
  have cp:0≤c:=by dsimp [c];apply div_nonneg _ (by positivity);nlinarith only [mul_nonneg (sub_nonneg.mpr rr.le) (by positivity:0≤1+ρ)]
  rw [addNoise_transform,norm_mul]
  by_cases small:h*‖v‖≤2*b
  · have e:=group_finite_band μ hm hp bp (le_refl (2*b)) rp rr gap v small
    apply (mul_le_mul_of_nonneg_left (norm_charFun_le_one _) (norm_nonneg _)).trans
    rw [mul_one];apply e.trans
    apply exp_le_exp.mpr
    have bound:h^2*‖v‖^2/4≤min (h^2*‖v‖^2) (b^2):=by
      apply le_min
      · nlinarith only [mul_nonneg (sq_nonneg h) (sq_nonneg ‖v‖)]
      · nlinarith only [pow_le_pow_left₀ (mul_nonneg hp.le (norm_nonneg v)) small 2]
    nlinarith only [mul_le_mul_of_nonneg_left bound (mul_nonneg cp (Nat.cast_nonneg m)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left portion cp) (sq_nonneg ‖v‖)]
  · have sx:8*π≤‖σ • v‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0<σ by dsimp [σ];positivity)]
      dsimp [σ];rw [div_mul_eq_mul_div,le_div_iff₀ bp]
      nlinarith only [mul_le_mul_of_nonneg_left (lt_of_not_ge small).le Real.pi_pos.le]
    rw [compactNoise_band p _ sx,norm_zero,mul_zero];positivity

end SelfNormalized.OrdinaryCLT
