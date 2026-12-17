import LiftedPhysicalRows
import IntegratedThreeDefect
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open BootstrapInterpolation
variable {Ω E:Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem split_primitive [FiniteDimensional ℝ E] (u s k:E){f g:E→ℝ}(hf:ContDiff ℝ 2 f)(hg:ContDiff ℝ 2 g):
    primitiveRem u s k (fun x=>f x-g x)=fun x=>primitiveRem u s k f x-primitiveRem u s k g x:=by
  letI : MeasurableSpace E:=borel E
  letI : BorelSpace E:=⟨rfl⟩
  funext x
  unfold primitiveRem
  rw [word_sub [u+s] (hf.of_le (by change (1:WithTop ℕ∞)≤2;decide)) (hg.of_le (by change (1:WithTop ℕ∞)≤2;decide)),word_sub [u,u] hf hg];ring

theorem three_signed_pointwise [FiniteDimensional ℝ E] (m:Marks Ω E){f:E→ℝ}(sf:ContDiff ℝ 6 f)(x y z:Ω)(o:E){A:ℝ}
    (ub:∀a b c,|m.R c z (m.R b y (m.R a x f)) o|≤A):
    |m.diffR z (m.diffR y (m.diffR x f)) o|≤8*A:=by
  let T:=fun (a b c:Bool)=>m.R c z (m.R b y (m.R a x f)) o
  have S(b):ContDiff ℝ 4 (m.R b x f):=primitive_smooth (i:=4) _ _ _ sf
  have S'(a b):ContDiff ℝ 2 (m.R b y (m.R a x f)):=primitive_smooth (i:=2) _ _ _ (S a)
  have split (c:Bool)(v:Ω){g h:E→ℝ}(sg:ContDiff ℝ 2 g)(sh:ContDiff ℝ 2 h):
      m.R c v (fun q=>g q-h q)=fun q=>m.R c v g q-m.R c v h q:=split_primitive _ _ _ sg sh
  have inner(b:Bool):m.R b y (m.diffR x f)=fun q=>m.R b y (m.R true x f) q-m.R b y (m.R false x f) q:=
    split _ _ ((S true).of_le (by decide)) ((S false).of_le (by decide))
  have out(c:Bool):m.R c z (m.diffR y (m.diffR x f)) o=
      (T true true c-T false true c)-(T true false c-T false false c):=by
    change m.R c z (fun q=>m.R true y (m.diffR x f) q-m.R false y (m.diffR x f) q) o=_
    simp_rw [inner]
    rw [split c z ((S' true true).sub (S' false true)) ((S' true false).sub (S' false false)),
      split c z (S' true true) (S' false true),split c z (S' true false) (S' false false)]
  have pair(b c):|T true b c-T false b c|≤2*A:=(abs_sub _ _).trans (by linarith only [ub true b c,ub false b c])
  have four(c):|m.R c z (m.diffR y (m.diffR x f)) o|≤4*A:=by
    rw [out];exact (abs_sub _ _).trans (by linarith only [pair true c,pair false c])
  exact (abs_sub _ _).trans (by linarith only [four true,four false])

/-- A product-envelope estimate for genuinely nested signed Bochner
integrals. Only the majorant needs a joint integrability proof. -/
theorem three_nested_bound (μ:Measure Ω)[IsProbabilityMeasure μ](f:Ω→Ω→Ω→ℝ)(G:ThreeRows Ω→ℝ)
    (gi:Integrable G (μ.prod (μ.prod μ)))(ub:∀x y z,|f x y z|≤G (x,y,z)):
    |∫x,∫y,∫z,f x y z ∂μ ∂μ ∂μ|≤∫w,G w ∂μ.prod (μ.prod μ):=by
  rw [integral_prod _ gi,←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le gi.integral_prod_left
  filter_upwards [gi.prod_right_ae] with x gx
  rw [integral_prod _ gx]
  apply norm_integral_le_of_norm_le gx.integral_prod_left
  filter_upwards [gx.prod_right_ae] with y gy
  exact norm_integral_le_of_norm_le gy (ae_of_all _ (fun z=>by simpa only [Real.norm_eq_abs] using ub x y z))

private theorem amplitudeNorms (u:ℝ)(pos:0≤u):
    ‖ax₃₁ (E:=E) u‖=u ∧ ‖ax₃₂ (E:=E) u‖=u ∧ ‖ax₃₃ (E:=E) u‖=u:=by
  simp [ax₃₁,ax₃₂,ax₃₃,Prod.norm_def,abs_of_nonneg pos,pos]

theorem three_curve_price [FiniteDimensional ℝ E]:
    ∃K:ℝ,1≤K ∧ ∀{f:E→ℝ}{H:ℝ},0≤H→ContDiff ℝ 10 f→(∀i≤10,∀x,‖iteratedFDeriv ℝ i f x‖≤H)→
    ∀(a b c:RowShape E)(u v w:ℝ)(o:E),‖a‖≤1→‖b‖≤1→‖c‖≤1→0≤u→0≤v→0≤w→
    physicalJet (threeAmplitudeLift a b c u v w f) (origin₃ o) (ax₃₁ u) (ax₃₂ v) (ax₃₃ w) 3 3 3 0 0 0=0→
    |curveRem a u (curveRem b v (curveRem c w f)) o|≤K*H*(u^4*v^3*w^3+u^3*v^4*w^3+u^3*v^3*w^4):=by
  obtain ⟨K,k1,bound⟩:=uniform_triple_lift (E:=E) 10
  refine ⟨K,k1,?_⟩;intro f H hp sf B a b c u v w o ha hb hc up vp wp jet
  rw [←exact_triple_branch a b c u v w sf]
  have sd:ContDiff ℝ 10 (threeAmplitudeLift a b c u v w f):=lifted_contDiff _ _ (lifted_contDiff _ _ (lifted_contDiff _ _ sf))
  have raw:=physical_three_taylor_zero sd (origin₃ o) (ax₃₁ u) (ax₃₂ v) (ax₃₃ w) (mul_nonneg (zero_le_one.trans k1) hp)
       (fun _ _ _ _ _ _=>bound a b c ha hb hc u v w f H hp sf B 10 le_rfl _) jet
  rw [(amplitudeNorms u up).1,(amplitudeNorms v vp).2.1,(amplitudeNorms w wp).2.2] at raw
  exact raw.trans_eq (by ring)
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.three_curve_price
#print axioms SelfNormalized.EmpiricalCalibration.three_signed_pointwise
