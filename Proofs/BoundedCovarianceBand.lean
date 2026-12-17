import CompactGroupEnvelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary Cramer

theorem pairsecond {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (f:Ω→ℝ)(meas:Measurable f)(i2:MemLp f 2 μ)(cent:(∫x,f x ∂μ)=0):
    Integrable (fun z:Ω×Ω=>(f z.1-f z.2)^2) (μ.prod μ) ∧
    (∫z:Ω×Ω,(f z.1-f z.2)^2 ∂μ.prod μ)=2*∫x,f x^2 ∂μ:=by
  let P:=μ.prod μ
  have ip:MeasurePreserving Prod.fst P μ:=⟨measurable_fst,by simp [P]⟩
  have iq:MeasurePreserving Prod.snd P μ:=⟨measurable_snd,by simp [P]⟩
  have a:MemLp (fun z:Ω×Ω=>f z.1) 2 P:=i2.comp_measurePreserving ip
  have b:MemLp (fun z:Ω×Ω=>f z.2) 2 P:=i2.comp_measurePreserving iq
  have fi:=i2.integrable (by norm_num)
  have prod:Integrable (fun z:Ω×Ω=>f z.1*f z.2) P:=fi.mul_prod fi
  have point(z:Ω×Ω):(f z.1-f z.2)^2=(f z.1)^2+(f z.2)^2-2*(f z.1*f z.2):=by ring
  refine ⟨(a.sub b).integrable_sq,?_⟩
  have iadd:Integrable (fun z:Ω×Ω=>(f z.1)^2+(f z.2)^2) (μ.prod μ):=a.integrable_sq.add b.integrable_sq
  simp_rw [point];rw [integral_sub iadd (prod.const_mul 2),integral_const_mul,
    integral_add a.integrable_sq b.integrable_sq,integral_prod_mul f f,cent,integral_fun_fst (fun x=>f x^2),integral_fun_snd (fun x=>f x^2)]
  simp;ring

/-- A bounded centered regular component always has a strict low-frequency
annular gap from its smallest covariance eigenvalue; no nonlattice condition. -/
theorem bounded_covariance_gap_explicit {p:ℕ}(μ:Measure (EV p))[IsProbabilityMeasure μ]
    {B b κ:ℝ}(B0:0<B)(bp:0<b)(kp:0<κ)(freq:4*B*b≤Real.pi)
    (support:∀ᵐ x ∂μ,‖x‖≤B)
    (cent:∀u:EV p,(∫x,⟪x,u⟫ ∂μ)=0)
    (spec:∀u:EV p,κ*‖u‖^2≤∫x,⟪x,u⟫^2 ∂μ):
    let ρ:=Real.sqrt (max 0 (1-4/Real.pi^2*κ*b^2))
    0≤ρ ∧ ρ<1 ∧ ∀u:EV p,b≤‖u‖→‖u‖≤2*b→‖charFun μ u‖≤ρ:=by
  intro ρ
  let θ:=4/Real.pi^2*κ*b^2
  have tp:0<θ:=by dsimp [θ];positivity
  refine ⟨Real.sqrt_nonneg _,by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (le_max_left 0 (1-θ)) (show max 0 (1-θ)<1 from max_lt (by norm_num) (by linarith)),?_⟩
  intro u ub uB
  let f:=fun x:EV p=>⟪x,u⟫
  have m:Measurable f:=by dsimp only [f];fun_prop
  have lim:∀ᵐ x ∂μ,|f x|≤B*‖u‖:=support.mono fun x hx=>(abs_real_inner_le_norm x u).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have lp:MemLp f 2 μ:=MemLp.of_bound m.aestronglyMeasurable _ (lim.mono fun x hx=>by simpa only [Real.norm_eq_abs] using hx)
  have ⟨ixy,es⟩:=pairsecond μ f m lp (cent u)
  have ip:MeasurePreserving Prod.fst (μ.prod μ) μ:=⟨measurable_fst,by simp⟩
  have iq:MeasurePreserving Prod.snd (μ.prod μ) μ:=⟨measurable_snd,by simp⟩
  have lpos:0≤(2/Real.pi^2:ℝ):=by positivity
  have ineq:∀ᵐ z:EV p×EV p ∂μ.prod μ,(2/Real.pi^2)*(f z.1-f z.2)^2≤1-Real.cos (f z.1-f z.2):=by
    filter_upwards [ip.quasiMeasurePreserving.ae lim,iq.quasiMeasurePreserving.ae lim] with z hz ha
    have lo:|f z.1-f z.2|≤Real.pi:=by
      apply (abs_sub _ _).trans;nlinarith only [hz,ha,mul_le_mul_of_nonneg_left uB B0.le,freq]
    linarith only [Real.cos_le_one_sub_mul_cos_sq lo]
  have ipt:Integrable (fun z:EV p×EV p=>1-Real.cos (f z.1-f z.2)) (μ.prod μ):=by
    apply (integrable_const (μ:=μ.prod μ) (2:ℝ)).mono' (show Measurable (fun z:EV p×EV p=>1-Real.cos (f z.1-f z.2)) from by fun_prop).aestronglyMeasurable
    filter_upwards with z;rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))];linarith [Real.neg_one_le_cos (f z.1-f z.2)]
  have v:=integral_mono_ae (ixy.const_mul _) ipt ineq
  rw [integral_const_mul,es,←deficit_identity μ f m] at v
  change 2/Real.pi^2*(2*∫x,⟪x,u⟫^2 ∂μ)≤1-‖charFun μ u‖^2 at v
  have md:θ≤(2/Real.pi^2)*(2*∫x,⟪x,u⟫^2 ∂μ):=by
    dsimp only [θ]
    have w:=(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le ub 2) kp.le).trans (spec u)
    linear_combination 2*(mul_le_mul_of_nonneg_left w lpos)
  exact Real.le_sqrt_of_sq_le <| (show ‖charFun μ u‖^2≤1-θ from by linarith).trans (le_max_right _ _)
theorem bounded_covariance_gap {p:ℕ}(μ:Measure (EV p))[IsProbabilityMeasure μ]
    {B b κ:ℝ}(B0:0<B)(bp:0<b)(kp:0<κ)(freq:4*B*b≤Real.pi)
    (support:∀ᵐ x ∂μ,‖x‖≤B)
    (cent:∀u:EV p,(∫x,⟪x,u⟫ ∂μ)=0)
    (spec:∀u:EV p,κ*‖u‖^2≤∫x,⟪x,u⟫^2 ∂μ):
    ∃ρ:ℝ,0≤ρ ∧ ρ<1 ∧ ∀u:EV p,b≤‖u‖→‖u‖≤2*b→‖charFun μ u‖≤ρ:=
  ⟨_,bounded_covariance_gap_explicit μ B0 bp kp freq support cent spec⟩
end SelfNormalized.OrdinaryCLT
