import RowAverage
import IteratePrimitive
open Set MeasureTheory Function
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E Ω:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
structure MeasMarks (m:Marks Ω E):Prop where
  u:∀a,Measurable (m.u a)
  s:∀a,Measurable (m.s a)
  k:∀a,Measurable (m.k a)

theorem MeasMarks.r {m:Marks Ω E}(h:MeasMarks m)(a):Measurable (m.r a):=(h.u a|>.add (h.s a)).add (h.k a)

theorem primitive_joint {m:Marks Ω E}(me:MeasMarks m)(a:Bool){f:E→ℝ}(hf:ContDiff ℝ 2 f):
    Measurable (fun w:Ω×E=>m.R a w.1 f w.2):=by
  let G:=fun z:E×E×E×E=>primitiveRem z.2.1 z.2.2.1 z.2.2.2 f z.1
  have fd:Continuous (fderiv ℝ f):=(hf.fderiv_right (m:=1) (by decide)).continuous
  have fdd:Continuous (fderiv ℝ (fderiv ℝ f)):= ((hf.fderiv_right (m:=1) (by decide)).fderiv_right (m:=0) (by decide)).continuous
  have cf:Continuous f:=hf.continuous
  have cg:Continuous G:=by
    unfold G;simp only [primitiveRem,two_dir _ _ hf]
    change Continuous (fun v:E×E×E×E=>f (v.1+(v.2.1+v.2.2.1+v.2.2.2))-
      (f v.1+fderiv ℝ f v.1 (v.2.1+v.2.2.1)+fderiv ℝ (fderiv ℝ f) v.1 v.2.1 v.2.1/2))
    fun_prop
  exact cg.measurable.comp (measurable_snd.prodMk
    (((me.u a).comp measurable_fst).prodMk (((me.s a).comp measurable_fst).prodMk ((me.k a).comp measurable_fst))))

theorem word_sub (w:List E){f g:E→ℝ}(hf:ContDiff ℝ w.length f)(hg:ContDiff ℝ w.length g):
  wordD w (fun x=>f x-g x)=fun x=>wordD w f x-wordD w g x:=by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    change ddir a (wordD w (fun x=>f x-g x))=_
    rw [ih (hf.of_le (by exact_mod_cast (Nat.le_succ w.length))) (hg.of_le (by exact_mod_cast (Nat.le_succ w.length)))]
    have t:{v:E→ℝ}→ContDiff ℝ (a::w).length v→Differentiable ℝ (wordD w v):=by
      intro v hv;apply ContDiff.differentiable (n:=1) _ (by decide);apply word_smooth (k:=1)
      convert hv using 1;congr 1;simp [Nat.add_comm]
    funext x
    change fderiv ℝ (fun z=>wordD w f z-wordD w g z) x a=_
    rw [fderiv_sub (t hf x) (t hg x)];rfl

theorem jet_sub {i:ℕ}{H K:ℝ}{f g:E→ℝ}(hf:jetBound i H f)(hg:jetBound i K g):
    jetBound i (H+K) (fun x=>f x-g x):=by
  refine ⟨hf.1.sub hg.1,?_⟩;intro w hw x
  rw [word_sub _ (hf.1.of_le (by exact_mod_cast hw)) (hg.1.of_le (by exact_mod_cast hw)),add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.2 _ hw _) (hg.2 _ hw _))

theorem jet_value {i:ℕ}{H:ℝ}{f:E→ℝ}(hf:jetBound i H f)(x:E):|f x|≤H:=by
  simpa [wordD,normWord] using hf.2 [] (by simp) x

def Marks.Jsum (m:Marks Ω E)(x:Ω):ℝ:=m.J true x+m.J false x
def Marks.diffR (m:Marks Ω E)(x:Ω)(f:E→ℝ)(z:E):ℝ:=m.R true x f z-m.R false x f z

theorem Marks.Jp (m:Marks Ω E)(a x):0≤m.J a x:=by unfold Marks.J primitiveCost;positivity
theorem Marks.Jsum_nonneg (m:Marks Ω E)(x):0≤m.Jsum x:=add_nonneg (m.Jp true _) (m.Jp false _)

theorem diffR_jet (m:Marks Ω E)(x:Ω){f:E→ℝ}{i:ℕ}{H:ℝ}(h0:0≤H)(hf:jetBound (i+3) H f):
    jetBound i (H*m.Jsum x) (m.diffR x f):=by
  have b(a:Bool):jetBound i (H*m.J a x) (m.R a x f):=jet_primitive h0 _ _ _ hf
  simpa only [Marks.Jsum,mul_add,Marks.diffR] using jet_sub (b true) (b false)

theorem actual_step {μ:Measure Ω}[IsProbabilityMeasure μ](m:Marks Ω E)(me:MeasMarks m)(matchM:MatchedPrimitives μ m)
    (iJ:∀a,Integrable (m.J a) μ){H:ℝ}(h0:0≤H){f:E→ℝ}(hf:jetBound 3 H f):
    rowDiff μ m.r f=fun z=>∫x,m.diffR x f z ∂μ:=by
  funext z
  have h2:=hf.1.of_le (by decide:(2:WithTop ℕ∞)≤3)
  have aR(a):Integrable (fun x=>m.R a x f z) μ:=by
    apply ((iJ a).const_mul H).mono' ((primitive_joint me a h2).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    filter_upwards with x
    exact jet_value (jet_primitive (i:=0) h0 (m.u a x) (m.s a x) (m.k a x) hf) z
  have aT(a):Integrable (fun x=>f (z+m.r a x)) μ:=by
    apply (integrable_const (μ:=μ) H).mono' (hf.1.continuous.measurable.comp (measurable_const.add (me.r a))).aestronglyMeasurable
    filter_upwards with x;exact jet_value hf _
  have eq(a):(fun x=>m.Q a x f z)=fun x=>f (z+m.r a x)-m.R a x f z:=by
    ext x;dsimp [Marks.Q,Marks.R,Marks.r,primitiveRem];ring
  have h:=primitiveMean matchM h2 z
  rw [eq,eq,integral_sub (aT true) (aR true),integral_sub (aT false) (aR false)] at h
  unfold rowDiff Marks.diffR
  rw [integral_sub (aT true) (aT false),integral_sub (aR true) (aR false)];linarith

/-- The actual k-fold signed row experiment. A smooth score with 3k derivatives
and matched primitive means/covariances costs the kth power of the sum of
the two one-row budgets, including for finite or discrete generating laws. -/
theorem actual_iter_primitive (μ:Measure Ω)[IsProbabilityMeasure μ]
    (m:Marks Ω E)(me:MeasMarks m)(matchM:MatchedPrimitives μ m)
    (iJ:∀a,Integrable (m.J a) μ)(k:ℕ){H:ℝ}(h0:0≤H){f:E→ℝ}(hf:jetBound (3*k) H f)(x:E):
    |(rowDiff μ m.r)^[k] f x|≤H*(∫y,m.Jsum y ∂μ)^k:=by
  have isum:Integrable m.Jsum μ:=(iJ true).add (iJ false)
  induction k generalizing H f x with
  | zero=>simpa using jet_value hf x
  | succ k ih=>
    have hg:jetBound (3*k+3) H f:=by simpa [Nat.mul_succ] using hf
    have sh:jetBound 3 H f:=⟨hg.1.of_le (by exact_mod_cast (show 3≤3*k+3 by omega)),fun w hw=>hg.2 w (by omega)⟩
    have hs:ContDiff ℝ 2 f:=sh.1.of_le (by decide)
    have jF:Measurable (Function.uncurry (fun y=>m.diffR y f)):=(primitive_joint me true hs).sub (primitive_joint me false hs)
    have J(y):jetBound (3*k) (H*m.Jsum y) (m.diffR y f):=diffR_jet m y h0 hg
    rw [iterate_succ_apply,actual_step m me matchM iJ h0 sh]
    rw [param_iter_integral μ μ m.r me.r jF (fun y=>H*m.Jsum y) (isum.const_mul H) (fun y=>jet_value (J y))]
    have bb(y):|(rowDiff μ m.r)^[k] (m.diffR y f) x|≤H*m.Jsum y*(∫y,m.Jsum y ∂μ)^k:=
      ih (mul_nonneg h0 (m.Jsum_nonneg _)) (J y) x
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((isum.const_mul H).mul_const ((∫y,m.Jsum y ∂μ)^k)) (ae_of_all _ bb)).trans_eq ?_
    rw [integral_mul_const,integral_const_mul,pow_succ];ring

end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.actual_iter_primitive
