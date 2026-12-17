import MixedPrimitive
open MeasureTheory Set
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E Ω Λ:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω] [MeasurableSpace Λ]

structure Marks (Ω E:Type*) where
  u:Bool→Ω→E
  s:Bool→Ω→E
  k:Bool→Ω→E

def Marks.r (m:Marks Ω E)(a:Bool)(x:Ω):E:=m.u a x+m.s a x+m.k a x
def Marks.J (m:Marks Ω E)(a:Bool)(x:Ω):ℝ:=primitiveCost (m.u a x) (m.s a x) (m.k a x)
def Marks.R (m:Marks Ω E)(a:Bool)(x:Ω)(f:E→ℝ):E→ℝ:=primitiveRem (m.u a x) (m.s a x) (m.k a x) f
def Marks.Q (m:Marks Ω E)(a:Bool)(x:Ω)(f:E→ℝ)(z:E):ℝ:=
  f z+wordD [m.u a x+m.s a x] f z+wordD [m.u a x,m.u a x] f z/2

structure MatchedPrimitives (μ:Measure Ω)(m:Marks Ω E):Prop where
  linear:∀L:E→L[ℝ]ℝ,
    (∀a,Integrable (fun x=>L (m.u a x+m.s a x)) μ) ∧
    ∫x,L (m.u true x+m.s true x) ∂μ=∫x,L (m.u false x+m.s false x) ∂μ
  quadratic:∀L:E→L[ℝ]E→L[ℝ]ℝ,
    (∀a,Integrable (fun x=>L (m.u a x) (m.u a x)) μ) ∧
    ∫x,L (m.u true x) (m.u true x) ∂μ=∫x,L (m.u false x) (m.u false x) ∂μ

theorem primitiveMean {μ:Measure Ω}[IsProbabilityMeasure μ]{m:Marks Ω E}(h:MatchedPrimitives μ m)
    {f:E→ℝ}(hf:ContDiff ℝ 2 f)(z:E):
    (∫x,m.Q true x f z ∂μ)=(∫x,m.Q false x f z ∂μ):=by
  let A:=fderiv ℝ f z
  let B:=fderiv ℝ (fderiv ℝ f) z
  have hs(a:Bool):(∫x,m.Q a x f z ∂μ) = f z+(∫x,A (m.u a x+m.s a x) ∂μ)+
      (∫x,B (m.u a x) (m.u a x) ∂μ)/2:=by
    dsimp only [Marks.Q];simp_rw [two_dir _ _ hf]
    change (∫x, f z+A (m.u a x+m.s a x)+B (m.u a x) (m.u a x)/2 ∂μ)=_
    have h1:=integral_add ((integrable_const (f z)).add ((h.linear A).1 a)) (((h.quadratic B).1 a).div_const 2)
    have h2:=integral_add (integrable_const (f z)) ((h.linear A).1 a)
    simp only [Pi.add_apply] at h1 h2
    rw [h1,h2,integral_div]
    simp
  rw [hs,hs,(h.linear A).2,(h.quadratic B).2]

theorem fourDiff_integral {μ:Measure Ω}{ν:Measure Λ}[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {H:Bool→Bool→Ω→Λ→ℝ}(ih:∀a b,Integrable (fun z:Ω×Λ=>H a b z.1 z.2) (μ.prod ν)):
    (∫z:Ω×Λ,fourDiff H z.1 z.2 ∂μ.prod ν)=
       (∫z:Ω×Λ,H true true z.1 z.2 ∂μ.prod ν)-(∫z:Ω×Λ,H false true z.1 z.2 ∂μ.prod ν)-
       (∫z:Ω×Λ,H true false z.1 z.2 ∂μ.prod ν)+(∫z:Ω×Λ,H false false z.1 z.2 ∂μ.prod ν):=by
  unfold fourDiff
  have h1:=integral_add (((ih true true).sub (ih false true)).sub (ih true false)) (ih false false)
  have h2:=integral_sub ((ih true true).sub (ih false true)) (ih true false)
  have h3:=integral_sub (ih true true) (ih false true)
  simp only [Pi.add_apply,Pi.sub_apply] at h1 h2 h3
  rw [h1,h2,h3]

theorem fourDiff_mean_zero {μ:Measure Ω}{ν:Measure Λ}[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {H:Bool→Bool→Ω→Λ→ℝ}(ih:∀a b,Integrable (fun z:Ω×Λ=>H a b z.1 z.2) (μ.prod ν))
    (cond:(∀b y,(∫x,H true b x y ∂μ)=(∫x,H false b x y ∂μ)) ∨
           (∀a x,(∫y,H a true x y ∂ν)=(∫y,H a false x y ∂ν))):
    (∫z:Ω×Λ,fourDiff H z.1 z.2 ∂μ.prod ν)=0:=by
  rw [fourDiff_integral ih]
  rcases cond with h|h
  · have b(b): (∫z:Ω×Λ,H true b z.1 z.2 ∂μ.prod ν)=(∫z:Ω×Λ,H false b z.1 z.2 ∂μ.prod ν):=by
      rw [integral_prod_symm _ (ih true b),integral_prod_symm _ (ih false b)]
      simp_rw [h b]
    rw [b true,b false];ring
  · have a(a): (∫z:Ω×Λ,H a true z.1 z.2 ∂μ.prod ν)=(∫z:Ω×Λ,H a false z.1 z.2 ∂μ.prod ν):=by
      rw [integral_prod _ (ih a true),integral_prod _ (ih a false)]
      simp_rw [h a]
    rw [a true,a false];ring

def qInner (m:Marks Ω E)(n:Marks Λ E)(f:E→ℝ)(z:E)(a b:Bool)(x:Ω)(y:Λ):ℝ:=n.Q b y f (z+m.r a x)
def qOuter (m:Marks Ω E)(n:Marks Λ E)(f:E→ℝ)(z:E)(a b:Bool)(x:Ω)(y:Λ):ℝ:=m.Q a x (n.R b y f) z

/-- The actual signed pair of row-update experiments, controlled just with
matched primitive linear and quadratic moments. The other integrability
assumptions are only on the displayed degree-two jets, one in each row. -/
theorem primitive_pair_expectation (μ:Measure Ω)(ν:Measure Λ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (m:Marks Ω E)(n:Marks Λ E)(hm:MatchedPrimitives μ m)(hn:MatchedPrimitives ν n)
    (f:E→ℝ)(hf:ContDiff ℝ 6 f)(z:E){H:ℝ}(h0:0≤H)(bd:∀i≤6,∀w,‖iteratedFDeriv ℝ i f w‖≤H)
    (A:Ω→ℝ)(L:Λ→ℝ)(iA:Integrable A μ)(iL:Integrable L ν)
    (ma:∀a x,m.J a x≤A x)(nl:∀b y,n.J b y≤L y)
    (oq:∀a b,Integrable (fun w:Ω×Λ=>qOuter m n f z a b w.1 w.2) (μ.prod ν))
    (iq:∀a b,Integrable (fun w:Ω×Λ=>qInner m n f z a b w.1 w.2) (μ.prod ν))
    (me:AEStronglyMeasurable (fun w:Ω×Λ=>fourDiff (fun a b x y=>m.R a x (n.R b y f) z) w.1 w.2) (μ.prod ν)):
    |∫w:Ω×Λ,fourDiff (fun a b x y=>f (z+m.r a x+n.r b y)) w.1 w.2 ∂μ.prod ν|
       ≤4*H*(∫x,A x ∂μ)*(∫y,L y ∂ν):=by
  let O:=qOuter m n f z
  let I:=qInner m n f z
  let R:=fun a b x y=>m.R a x (n.R b y f) z
  have eO:=fourDiff_mean_zero oq (Or.inl (fun b y=>primitiveMean hm
    (primitive_smooth (i:=2) (n.u b y) (n.s b y) (n.k b y) (hf.of_le (by decide))) z))
  have eI:=fourDiff_mean_zero iq (Or.inr (fun a x=>primitiveMean hn (hf.of_le (by decide)) (z+m.r a x)))
  have e(a b x y):f (z+m.r a x+n.r b y)=R a b x y+O a b x y+I a b x y:=by
    dsimp [R,O,I,qOuter,qInner,Marks.r,Marks.R,Marks.Q,primitiveRem];ring
  let T:=fun (F:Bool→Bool→Ω→Λ→ℝ) (w:Ω×Λ)=>fourDiff F w.1 w.2
  have ie (F:Bool→Bool→Ω→Λ→ℝ)(itt:∀a b,Integrable (fun w:Ω×Λ=>F a b w.1 w.2) (μ.prod ν)):
      Integrable (T F) (μ.prod ν):=(((itt true true).sub (itt false true)).sub (itt true false)).add (itt false false)
  have ub(x:Ω)(y:Λ)(a b):|R a b x y|≤H*(A x*L y):=by
    have jm:0≤m.J a x:=by unfold Marks.J primitiveCost;positivity
    have jn:0≤n.J b y:=by unfold Marks.J primitiveCost;positivity
    have hl:=primitive_two_rows (m.u a x) (m.s a x) (m.k a x) (n.u b y) (n.s b y) (n.k b y) z hf h0 bd
    change |R a b x y|≤(H*n.J b y)*m.J a x at hl
    rw [mul_right_comm,mul_assoc] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul (ma a x) (nl b y) jn (jm.trans (ma a x))) h0)
  have absR(w:Ω×Λ):‖T R w‖≤(4*H)*(A w.1*L w.2):=by
    rw [Real.norm_eq_abs];dsimp only [T,fourDiff]
    obtain ⟨i0,i1⟩:=abs_le.mp (ub w.1 w.2 true true)
    obtain ⟨j0,j1⟩:=abs_le.mp (ub w.1 w.2 false true)
    obtain ⟨k0,k1⟩:=abs_le.mp (ub w.1 w.2 true false)
    obtain ⟨l0,l1⟩:=abs_le.mp (ub w.1 w.2 false false)
    apply abs_le.mpr;constructor <;>nlinarith only [i0,i1,j0,j1,k0,k1,l0,l1]
  have B:Integrable (fun w:Ω×Λ=>(4*H)*(A w.1*L w.2)) (μ.prod ν):=(iA.mul_prod iL).const_mul _
  have ri:Integrable (T R) (μ.prod ν):=B.mono' me (ae_of_all _ absR)
  have eq:(fun w:Ω×Λ=>fourDiff (fun a b x y=>f (z+m.r a x+n.r b y)) w.1 w.2)=
      fun w=>T R w+T O w+T I w:=by
    ext w;dsimp only [T,fourDiff];rw [e,e,e,e];ring
  have hy:=integral_add (ri.add (ie O oq)) (ie I iq)
  have hx:=integral_add ri (ie O oq)
  simp only [Pi.add_apply] at hx hy
  rw [eq,hy,hx]
  change (∫w,T O w ∂μ.prod ν)=0 at eO
  change (∫w,T I w ∂μ.prod ν)=0 at eI
  rw [eO,eI,add_zero,add_zero,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le B (ae_of_all _ absR)).trans_eq ?_
  rw [integral_const_mul,integral_prod_mul];ring

end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.primitive_pair_expectation
