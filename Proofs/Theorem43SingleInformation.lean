import Theorem43SingleDense

/-!
# Theorem 4.3. Ordinary single wild bootstrap for absolute maxima

The namespace SelfNormalized.WildCube.Information contains the new proofs.
The sample mean is subtracted and the bootstrap denominators are recomputed.
All coordinates enter the left quantile and the observed maximum.

* edited_uniform_rate and edited_exponential give the original rate above
  a polynomial dimension threshold and the uniform signed expansion in the
  class Edited. Only its Gaussian reference must have independent entries.
* edited_high gives the rate for a more general law coupled to an intermediate
  row of small relative entropy from the Gaussian with its covariance.
* sparse_high and sparse_exponential allow a dense Gaussian reference.
* all_dimensions displays the additional terms at arbitrary n,p under Near.
* signed_centering controls the difference of the two unconditional means.
* zero_before_centering needs zero joint third moments in place of symmetry.

The coupling and entropy assumptions do real work in these theorems.
The dimension-uniform upper bound in WildCube.Theorem43Single under Data
alone is outside the conclusions of this file. See README.md for details.
-/

/-! ## Exponential weights and the price of one deletion -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

def wgt (s x:ℝ) := exp (s*x-|s|)

theorem wgt_mem (s:ℝ) {x:ℝ} (h:x∈Icc (0:ℝ) 1) : wgt s x∈Icc (0:ℝ) 1 := by
  refine ⟨(exp_pos _).le,exp_le_one_iff.mpr (sub_nonpos.mpr ?_)⟩
  exact (mul_le_mul_of_nonneg_right (le_abs_self s) h.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) h.2)

theorem wgt_slope {s x y u:ℝ} (cap:|s| *u≤1) (err:y-x∈Icc (0:ℝ) u) :
    |wgt s y-wgt s x| ≤ exp 1*|s| *wgt s x*(y-x) := by
  have wp:0<wgt s x:=exp_pos _
  let a:=s*(y-x)
  have da:|a|=|s| *(y-x):=by unfold a;rw [abs_mul,abs_of_nonneg err.1]
  have aa:|a|≤1:=da.trans_le ((mul_le_mul_of_nonneg_left err.2 (abs_nonneg s)).trans cap)
  have eq:wgt s y-wgt s x=wgt s x*(exp a-1):=by
    unfold wgt a; rw [mul_sub,←exp_add,mul_one];congr 2;ring
  rw [eq,abs_mul,abs_of_pos wp]
  have b:|exp a-1| ≤ exp 1*|a|:=by
    have e := Real.add_one_le_exp a
    have t := Real.add_one_le_exp (-a)
    rw [exp_neg] at t
    have j := mul_le_mul_of_nonneg_right t (exp_pos a).le
    rw [inv_mul_cancel₀ (exp_pos a).ne'] at j
    apply abs_le.mpr
    constructor
    · linarith only [e,neg_abs_le a,le_mul_of_one_le_left (abs_nonneg a)
        (Real.one_le_exp (by norm_num : (0:ℝ)≤1))]
    · linarith only [j,mul_le_mul_of_nonneg_left (le_abs_self a) (exp_pos a).le,
        mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((le_abs_self a).trans aa)) (abs_nonneg a)]
  exact (mul_le_mul_of_nonneg_left b wp.le).trans_eq (by rw [da];ring)

theorem point_cost {s x y u a b:ℝ} (cap:|s| *u≤1) (err:y-x∈Icc (0:ℝ) u)
    (diff:|a-b|≤u) :
    s*((wgt s x*a-wgt s x*b)+(wgt s y*b-wgt s y*a)) ≤
    (exp 1*s^2*u)*(wgt s x*(y-x)) := by
  rw [show s*((wgt s x*a-wgt s x*b)+(wgt s y*b-wgt s y*a))=
    s*(wgt s y-wgt s x)*(b-a) by ring]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_sub_comm b]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (wgt_slope cap err) (abs_nonneg s))
    diff (abs_nonneg _) (by have :=err.1;unfold wgt;positivity)).trans_eq
  ring_nf
  simp only [sq_abs]; ring

end SelfNormalized.WildCube.Information
end
end

/-! ## Replacing one independent input -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
variable {Z:Type*} [MeasurableSpace Z] (Q:Measure Z) [IsProbabilityMeasure Q]
  {f:(Fin p→Z)→ℝ} {g: Fin p→(Fin p→Z)→ℝ} {u s:ℝ}

theorem wmeas {X:Type*} [MeasurableSpace X] {q:X→ℝ} (s:ℝ) (m:Measurable q) :
    Measurable (fun x=>wgt s (q x)) := by unfold wgt;fun_prop

theorem wswap (h:Control f g u 1) (s:ℝ) (S:Finset (Fin p)) (i:Fin p) (hi:i∉S) :
    potential Q (fun z=>wgt s (g i z)) f (insert i S) =
    potential Q (fun z=>wgt s (g i z)) f S := by
  let F := fun z : (Fin p → Z) × (Fin p → Z) => wgt s (g i z.1)*f (mix S z)
  have fm : Measurable F := (wmeas s ((h.gm i).comp measurable_fst)).mul (h.fm.comp (mix_m S))
  have eq (z) : F (exchange i z) = wgt s (g i z.1) * f (mix (insert i S) z) := by
    unfold F
    rw [exchange_mix S i hi,h.skip i (exchange i z).1 z.1 (by
      intro j hj; simp [exchange,mix,hj])]
  unfold potential
  simp_rw [←eq]
  rw [← integral_map (exchange_law Q i).measurable.aemeasurable fm.aestronglyMeasurable,
    (exchange_law Q i).map_eq]

theorem wdiff_int (h:Control f g u 1) (s:ℝ) (i:Fin p) :
    Integrable (fun z=>wgt s (f z.1)*(g i z.1-f z.1)) (pairs Q p) := by
  let X:=pairs Q p
  exact prod_int X (wmeas s (h.fm.comp measurable_fst))
    (((h.gm i).comp measurable_fst).sub (h.fm.comp measurable_fst))
    (fun z=>wgt_mem s (h.fr _)) (fun z=>⟨(h.err i _).1,
      (sub_le_self _ (h.fr _).1).trans (h.gr i _).2⟩)

theorem wstep (h:Control f g u 1) (cap:|s| *u≤1) (S:Finset (Fin p)) (i:Fin p)
    (hi:i∉S) :
    s*(potential Q (fun z=>wgt s (f z)) f S -
      potential Q (fun z=>wgt s (f z)) f (insert i S)) ≤
    (exp 1*s^2*u)*(∫z,wgt s (f z.1)*(g i z.1-f z.1) ∂pairs Q p) := by
  let μ:=pairs Q p
  let T:=insert i S
  have fi (v) := prod_int μ (wmeas s (h.fm.comp measurable_fst)) (h.fm.comp (mix_m v))
    (fun z => wgt_mem s (h.fr z.1)) (fun z => h.fr (mix v z))
  have gi (v) := prod_int μ (wmeas s ((h.gm i).comp measurable_fst)) (h.fm.comp (mix_m v))
    (fun z => wgt_mem s (h.gr i z.1)) (fun z => h.fr (mix v z))
  let a:=exp 1*s^2*u
  have cmp : (∫ z,s*((wgt s (f z.1)*f (mix S z)-wgt s (f z.1)*f (mix T z)) +
          (wgt s (g i z.1)*f (mix T z)-wgt s (g i z.1)*f (mix S z))) ∂μ) ≤
      ∫ z, a*(wgt s (f z.1)*(g i z.1-f z.1)) ∂μ := by
    apply integral_mono ((((fi S).sub (fi T)).add ((gi T).sub (gi S))).const_mul s)
      ((wdiff_int Q h s i).const_mul a)
    intro z
    have e : g i (mix S z) = g i (mix T z) :=
      h.skip i _ _ (fun j hj => by simp [T,mix,hj])
    apply point_cost cap (h.err ..)
    simp only [Function.comp_apply]
    exact abs_le.mpr ⟨by linarith only [(h.err i (mix T z)).1,(h.err i (mix S z)).2,e],
      by linarith only [(h.err i (mix S z)).1,(h.err i (mix T z)).2,e]⟩
  erw [integral_const_mul,integral_add ((fi S).sub (fi T)) ((gi T).sub (gi S)),
    integral_sub (fi S) (fi T), integral_sub (gi T) (gi S), integral_const_mul] at cmp
  let x := fun z=>wgt s (f z)
  let y := fun z=>wgt s (g i z)
  change s*(potential Q x f S - potential Q x f T +
      (potential Q y f T - potential Q y f S)) ≤ _ at cmp
  have eq:potential Q y f T=potential Q y f S:=wswap Q h s S i hi
  rw [eq,sub_self,add_zero] at cmp
  exact cmp

end SelfNormalized.WildCube.Information
end
end

/-! ## From covariance to an exponential moment -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
variable {Z:Type*} [MeasurableSpace Z] (Q:Measure Z) [IsProbabilityMeasure Q]
  {f:(Fin p→Z)→ℝ} {g: Fin p→(Fin p→Z)→ℝ} {u s:ℝ}

theorem tilted_covariance (h:Control f g u 1) (up:0≤u) (cap:|s| *u≤1) :
    let μ:=vecLaw Q p
    let W := fun z=>wgt s (f z)
    s*((∫x,W x*f x ∂μ)-(∫x,W x ∂μ)*(∫x,f x ∂μ)) ≤
      (exp 1*s^2*u)*(∫x,W x ∂μ) := by
  intro μ W
  let a:=fun i:Fin p=>∫z,W z.1*(g i z.1-f z.1) ∂pairs Q p
  let c:=exp 1*s^2*u
  have tel (S:Finset (Fin p)) :
      s*(potential Q W f ∅-potential Q W f S) ≤ c*∑ i∈S,a i := by
    induction S using Finset.induction with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,mul_add]
      have step:s*(potential Q W f S-potential Q W f (insert i S))≤c*a i:=wstep Q h cap S i hi
      linarith only [step,ih]
  have b:(∑i,a i) ≤ ∫x,W x ∂μ := by
    unfold a
    rw [←integral_finset_sum _ (fun i _=>wdiff_int Q h s i)]
    apply (integral_mono (integrable_finset_sum _ (fun i _=>wdiff_int Q h s i))
      (good_int _ (wmeas s (h.fm.comp measurable_fst))
        (fun x=>wgt_mem s (h.fr x.1))) ?_).trans_eq
    · exact (integral_fun_fst (μ:=μ) (ν:=μ) W).trans (by simp)
    · intro z
      change (∑i,W z.1*(g i z.1-f z.1))≤W z.1
      rw [←Finset.mul_sum]
      exact mul_le_of_le_one_right (exp_pos _).le (h.total _)
  have bd:=(tel Finset.univ).trans (mul_le_mul_of_nonneg_left b (by unfold c;positivity))
  have start:potential Q W f ∅=∫x,W x*f x ∂μ:=by
    have e (z : (Fin p → Z) × (Fin p → Z)) : mix ∅ z = z.1 := by ext; simp [mix]
    unfold potential pairs
    simp_rw [e]
    rw [integral_fun_fst (fun x=>W x*f x),measureReal_univ_eq_one,one_smul]
  have finish:potential Q W f Finset.univ = (∫x,W x ∂μ)*(∫x,f x ∂μ):=by
    have e (z : (Fin p → Z) × (Fin p → Z)) : mix Finset.univ z = z.2 := by ext; simp [mix]
    unfold potential pairs
    simp_rw [e]
    exact integral_prod_mul W f
  rw [start,finish] at bd
  exact bd

theorem exp_support (s m c x : ℝ) :
    exp (s*(x-m)) ≤ exp c + exp (|s|-s*m) *
      (s*(wgt s x*x-wgt s x*m)-c*wgt s x) := by
  have e:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c-s*(x-m))) (exp_pos (s*(x-m))).le
  rw [mul_add,←exp_add,add_sub_cancel,mul_one] at e
  have a:exp (s*(x-m))=exp (|s|-s*m)*wgt s x:=by
    unfold wgt;rw [← exp_add];congr 1;ring
  rw [a] at e ⊢
  linarith only [e]

theorem laplace (h:Control f g u 1) (up:0≤u) (cap:|s| *u≤1) :
    let μ:=vecLaw Q p
    (∫x,exp (s*(f x-(∫y,f y ∂μ))) ∂μ) ≤ exp (exp 1*s^2*u) := by
  intro μ
  let m:=∫x,f x ∂μ
  let c:=exp 1*s^2*u
  let W:=fun z=>wgt s (f z)
  have wi:Integrable W μ:=good_int μ (wmeas s h.fm) (fun x=>wgt_mem s (h.fr x))
  have fi:Integrable (fun x=>W x*f x) μ:=prod_int μ (wmeas s h.fm) h.fm
    (fun x=>wgt_mem s (h.fr x)) h.fr
  have l:Integrable (fun x=>exp (s*(f x-m))) μ := by
    have eq (x):exp (s*(f x-m))=exp (|s|-s*m)*W x:=by
      unfold W wgt;rw [←exp_add];congr 1;ring
    simp_rw [eq]; exact wi.const_mul _
  let k:=exp (|s|-s*m)
  have a:=fi.sub (wi.mul_const m)
  have b:=(a.const_mul s).sub (wi.const_mul c)
  apply (integral_mono l ((integrable_const (exp c)).add (b.const_mul k))
    (fun x=>exp_support s m c (f x))).trans
  erw [integral_add (integrable_const (exp c)) (b.const_mul k),
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,
    integral_sub (a.const_mul s) (wi.const_mul c),integral_const_mul,
    integral_sub fi (wi.mul_const m),integral_mul_const,integral_const_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (sub_nonpos.mpr (tilted_covariance Q h up cap)))

end SelfNormalized.WildCube.Information
end
end

/-! ## Two independent samples -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
variable [NeZero p] (F:Transform p)
theorem shift_exp (h:matching ν B) (tp:0≤t) (x:Rows n p) (s a:ℝ) (cap:|a| * price B t ≤ 1) :
    let f:=fun z:Rows n p=>wildCDF ν t (F.map (x+s • z))
    (∫z,exp (a*(f z-(∫y,f y ∂arrayLaw n p))) ∂arrayLaw n p) ≤ exp (exp 1*a^2*price B t) := by
  intro f
  have m:Measurable f:=(wildCDF_measurable ν t).comp (F.maps.comp (by fun_prop:Measurable (fun z=>x+s • z)))
  let μ:=vecLaw (iidNormal n) p
  let flip:=fun z:Fin p→Vec n=> fun i j=>z j i
  have law:MeasurePreserving flip μ (arrayLaw n p):=sample_transpose p n
  have id : (∫z,f z ∂arrayLaw n p)=(∫z,f (flip z) ∂μ) := by
    rw [←law.map_eq,integral_map law.measurable.aemeasurable m.aestronglyMeasurable]
  have k:Measurable (fun z=>exp (a*(f z-(∫y,f (flip y) ∂μ)))):=by fun_prop
  rw [id,←law.map_eq,integral_map law.measurable.aemeasurable k.aestronglyMeasurable]
  exact laplace (iidNormal n) (F.shift_control h tp x s) (by unfold price;positivity) cap

theorem exp_int {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
    {f:X→ℝ} (m:Measurable f) (mf:∀x,f x∈Icc (0:ℝ) 1) (a b:ℝ) :
    Integrable (fun x=>exp (a*(f x-b))) μ := by
  apply (integrable_const (exp (|a|+|a*b|))).mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  rw [mul_sub]
  linarith only [(mul_le_mul_of_nonneg_right (le_abs_self a) (mf x).1).trans
    (mul_le_of_le_one_right (abs_nonneg a) (mf x).2),neg_abs_le (a*b)]

def inc (ν:ProbabilityMeasure ℝ) (t a:ℝ) (x y:Rows n p) :=
  exp (a*(wildCDF ν t (F.map x)-wildCDF ν t (F.map y)))

theorem inc_m {Z:Type*} [MeasurableSpace Z] {x y:Z→Rows n p} {a:ℝ}
    (mx:Measurable x) (my:Measurable y) : Measurable (fun z=>inc F ν t a (x z) (y z)) :=
  (measurable_const.mul (((wildCDF_measurable ν t).comp (F.maps.comp mx)).sub
    ((wildCDF_measurable ν t).comp (F.maps.comp my)))).exp

theorem inc_i {Z:Type*} [MeasurableSpace Z] {μ:Measure Z} [IsProbabilityMeasure μ]
    {x y:Z→Rows n p} {a:ℝ} (mx:Measurable x) (my:Measurable y) :
    Integrable (fun z=>inc F ν t a (x z) (y z)) μ := by
  apply (integrable_const (exp |a|)).mono' (inc_m F mx my).aestronglyMeasurable
  filter_upwards with z
  unfold inc
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  have l:=wildCDF_mem ν t (F.map (x z))
  have r:=wildCDF_mem ν t (F.map (y z))
  exact abs_le.mpr ⟨by linarith [l.1,r.2],by linarith [l.2,r.1]⟩

theorem exp_pair (a x y m:ℝ) : exp (a*(x-y)) ≤
    (exp ((2*a)*(x-m))+exp ((-(2*a))*(y-m)))/2 := by
  have w:=sq_nonneg (exp (a*(x-m))-exp (a*(m-y)))
  rw [sub_sq, sq, mul_assoc,←exp_add,←exp_add,sq,←exp_add] at w
  rw [show a*(x-m)+a*(x-m)=2*a*(x-m) by ring,
    show a*(x-m)+a*(m-y)=a*(x-y) by ring,
    show a*(m-y)+a*(m-y)=-(2*a)*(y-m) by ring] at w
  linarith

end SelfNormalized.WildCube.Information
end
end

/-! ## Gaussian inputs with a deterministic shift -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
variable [NeZero p] (G:Transform p)
theorem local_pair (h:matching ν B) (tp:0≤t) (x:Rows n p)
    (A D:Mat p) (s u a:ℝ) (cap:|2*a| *price B t≤1)
    (law:∀v:ℝ,v^2=u^2 → (s • (1:Mat p))*(s • (1:Mat p))ᵀ =
        D*Dᵀ+(v • A)*(v • A)ᵀ) :
    (∫w,inc G ν t a (x+comb A D (-u) w) (x+comb A D u w) ∂tw n p) ≤
      exp (exp 1*(2*a)^2*price B t) := by
  let f:=fun z:Rows n p=>wildCDF ν t (G.map (x+z))
  let m:=∫z,f (s • z) ∂arrayLaw n p

  let r:=fun b:ℝ=>fun z:Rows n p=>exp (b*(f z-m))
  have fm:Measurable f:=(wildCDF_measurable ν t).comp (G.maps.comp (measurable_const.add measurable_id))
  have rm (b):Measurable (r b):=by unfold r;fun_prop
  have q (v b:ℝ) (e:v^2=u^2) (c:|b| *price B t≤1) :
      Integrable (fun w=>r b (comb A D v w)) (tw n p) ∧
      (∫w,r b (comb A D v w) ∂tw n p) ≤ exp (exp 1*b^2*price B t) := by
    have l:=comb_law n A D s v (law v e)
    constructor
    · exact exp_int (fm.comp (comb_m ..)) (fun _=>wildCDF_mem ..) b m
    · rw [←integral_map l.measurable.aemeasurable (rm b).aestronglyMeasurable,l.map_eq,
        integral_map (show Measurable (fun z:Rows n p=>s • z) by fun_prop).aemeasurable
        (rm b).aestronglyMeasurable]
      exact shift_exp G h tp x s b c
  have left:=q (-u) (2*a) (by ring) cap
  have right:=q u (-(2*a)) rfl (by rw [abs_neg];exact cap)
  have est (w:Rows n p × Rows n p) :
      inc G ν t a (x+comb A D (-u) w) (x+comb A D u w) ≤
      (r (2*a) (comb A D (-u) w) + r (-(2*a)) (comb A D u w))/2 :=
    exp_pair a (f _) (f _) m
  apply (integral_mono
    (inc_i G (measurable_const.add (comb_m ..)) (measurable_const.add (comb_m ..)))
    ((left.1.add right.1).div_const (2:ℝ)) est).trans
  simp only [Pi.add_apply]
  rw [integral_div,integral_add left.1 right.1]
  have q':=right.2
  rw [neg_sq] at q'
  linarith only [left.2,q']

end SelfNormalized.WildCube.Information
end
end

/-! ## Midpoint of a short Gaussian rotation -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open Dense.Transform (path path_m)
variable [NeZero p] (G:Transform p)
theorem midpoint_exp {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (h:matching ν B) (tp:0≤t) (b:ℝ) (cap:|2*b| *price B t≤1) (n:ℕ)
    (r:ℝ) (small:(sin r)^2*K ≤ κ) :
    (∫w,inc G ν t b (cos r • w.1+(-sin r) • w.2) (cos r • w.1+sin r • w.2)
      ∂twins (sample P n)) ≤ exp (exp 1*(2*b)^2*price B t) := by
  let μ:=arrayLaw n p
  let Q:=sample P n
  let c:=cos r
  let s:=sin r
  obtain ⟨C,D,mid,law⟩:=half_factors rep sp kp r small
  let F := fun w:Rows n p × Rows n p => inc G ν t b (w.1 + (-s) • w.2) (w.1+s • w.2)
  have fm : Measurable F := inc_m G (by fun_prop) (by fun_prop)
  let T:=fun x:Rows n p => c • x
  have tt : MeasurePreserving T Q (Q.map T):= ⟨by unfold T;fun_prop,rfl⟩
  have source:=tt.prod (MeasurePreserving.id Q)
  have target:=((mid_law rep n c mid).prod (rep.map n)).comp
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ μ μ))
  let L := fun w:Rows n p × (Rows n p × Rows n p)=>push C w.1+comb A D (-s) w.2
  let R := fun w:Rows n p × (Rows n p × Rows n p)=>push C w.1+comb A D s w.2
  let H := fun w => inc G ν t b (L w) (R w)
  have ih: Integrable H (μ.prod (tw n p)) := inc_i G
    (((push_m _).comp measurable_fst).add ((comb_m ..).comp measurable_snd))
    (((push_m _).comp measurable_fst).add ((comb_m ..).comp measurable_snd))
  change (∫w, F (Prod.map T id w) ∂Q.prod Q) ≤ _
  rw [transport source target fm]
  have idh : (fun w=>F ((Prod.map (fun z:Rows n p × Rows n p=>push C z.1+push D z.2)
      (transformedRows n A) ∘ MeasurableEquiv.prodAssoc.symm) w))=H := by
    funext w
    change inc G ν t b (push C w.1+push D w.2.1+(-s) • push A w.2.2)
      (push C w.1+push D w.2.1+s • push A w.2.2) = _
    rw [add_assoc,add_assoc]
    rfl
  rw [idh,integral_prod H ih]
  apply (integral_mono ih.integral_prod_left (integrable_const (exp (exp 1*(2*b)^2*price B t)))
    (fun z=>local_pair G h tp (push C z) A D (sqrt κ) s b cap law)).trans
  simp

theorem step_exp {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (h:matching ν B) (tp:0≤t) (b:ℝ) (cap:|2*b| *price B t≤1) (n:ℕ)
    (a r:ℝ) (small:(sin r)^2*K ≤ κ) :
    (∫w,inc G ν t b (path a w) (path (a+2*r) w) ∂twins (sample P n)) ≤ exp (exp 1*(2*b)^2*price B t) := by
  let F:=fun w:Rows n p × Rows n p=>
    inc G ν t b (cos r • w.1+(-sin r) • w.2) (cos r • w.1+sin r • w.2)
  have fm:Measurable F:=inc_m G (by fun_prop) (by fun_prop)
  have v (w:Rows n p × Rows n p) : inc G ν t b (path a w) (path (a+2*r) w) =
      F (spin (a+r) w) := by
    have u:=spin_add (a+r) (-r) w
    rw [add_neg_cancel_right,Real.cos_neg,Real.sin_neg] at u
    have l:=spin_add (a+r) r w
    rw [show a+r+r=a+2*r by ring] at l
    unfold path F
    rw [u,l]
  simp_rw [v]
  have m:=spin_sample rep n (a+r)
  rw [←integral_map m.measurable.aemeasurable fm.aestronglyMeasurable,m.map_eq]
  exact midpoint_exp G rep sp kp h tp b cap n r small


omit [NeZero p] in
theorem convex_chain (g:ℕ→ℝ) (m:ℕ) (b:ℝ) :
    (m:ℝ)*exp (b*(g 0-g m)) ≤
      ∑i∈Finset.range m,exp (((m:ℝ)*b)*(g i-g (i+1))) := by
  let z:=b*(g 0-g m)
  have v (y:ℝ) : exp z*(y-z+1)≤exp y:=by
    have q:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-z)) (exp_pos z).le
    rw [←exp_add,add_sub_cancel] at q
    exact q
  apply le_trans _ (Finset.sum_le_sum (s:=Finset.range m)
    (fun i _=>v (((m:ℝ)*b)*(g i-g (i+1)))))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_range_sub',Finset.sum_const,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    nsmul_eq_mul]
  unfold z
  exact le_of_eq (by ring)

end SelfNormalized.WildCube.Information
end
end

/-! ## Joining successive rotations -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open Dense.Transform (path path_m)
variable [NeZero p] (G:Transform p)
theorem path_mgf {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (h:matching ν B) (tp:0≤t) (n m:ℕ)
    (mp:1≤m) (b:ℝ) (cap:|2*((m:ℝ)*b)| *price B t≤1)
    (r:ℝ) (small:(sin r)^2*K ≤ κ) (last:(m:ℝ)*(2*r)=π/2) :
    (∫w,inc G ν t b w.1 w.2 ∂twins (sample P n)) ≤
      exp (exp 1*(2*((m:ℝ)*b))^2*price B t) := by
  let μ:=twins (sample P n)
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure μ:=Measure.prod.instIsProbabilityMeasure _ _
  let θ:=fun i:ℕ=>(i:ℝ)*(2*r)
  let E:=fun i:ℕ=>fun w:Rows n p × Rows n p=>inc G ν t (m*b) (path (θ i) w) (path (θ (i+1)) w)
  have ie(i:ℕ):Integrable (E i) μ:=inc_i G (path_m ..) (path_m ..)
  have ub(i:ℕ):(∫ w,E i w ∂μ)≤exp (exp 1*(2*((m:ℝ)*b))^2*price B t) := by
    have id:θ (i+1)=θ i+2*r:=by unfold θ;push_cast;ring
    unfold E;rw [id];exact step_exp G rep sp kp h tp _ cap n _ r small
  have d(w:Rows n p × Rows n p) :
      (m:ℝ)*inc G ν t b w.1 w.2 ≤ ∑i∈Finset.range m,E i w := by
    have z : path (θ 0) w=w.1:=by simp [path,θ,spin]
    have u : path (θ m) w=w.2:=by simp [path,show θ m=π/2 from last,spin]
    have q:=convex_chain (fun i=>wildCDF ν t (G.map (path (θ i) w))) m b
    rw [z,u] at q
    exact q
  have pos:0<(m:ℝ):=by exact_mod_cast mp
  apply le_of_mul_le_mul_left _ pos
  rw [←integral_const_mul]
  apply (integral_mono ((inc_i G measurable_fst measurable_snd).const_mul _)
    (integrable_finset_sum (Finset.range m) (fun i _=>ie i)) d).trans
  rw [integral_finset_sum _ (fun i _=>ie i)]
  apply (Finset.sum_le_sum (s:=Finset.range m) (fun i _=>ub i)).trans_eq
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem independent_mgf (P:RowLaw p) (n:ℕ) (ν:ProbabilityMeasure ℝ) (t b:ℝ) :
    (∫x,exp (b*(wildCDF ν t x-meanCDF ν n P t)) ∂sample P n) ≤
    (∫w,exp (b*(wildCDF ν t w.1-wildCDF ν t w.2)) ∂twins (sample P n)) := by
  let μ:=sample P n
  haveI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let f:=wildCDF (n:=n) (p:=p) ν t
  let m:=meanCDF ν n P t
  let H:=fun w:Rows n p × Rows n p=> exp (b*(f w.1-f w.2))
  have hi:Integrable H (μ.prod μ):=
    inc_i (p:=p) (ν:=ν) (t:=t) (a:=b) ⟨fun _=>id,fun _=>measurable_id⟩
      measurable_fst measurable_snd
  have fi:Integrable f μ:=good_int μ (wildCDF_measurable ν t) (wildCDF_mem ν t)
  rw [show twins (sample P n)=μ.prod μ from rfl,integral_prod H hi]
  apply integral_mono (exp_int (wildCDF_measurable ν t) (wildCDF_mem ν t) b m)
    hi.integral_prod_left
  intro x
  let c:=exp (b*(f x-m))
  have e:Integrable (fun y=>H (x,y)) μ:=exp_int (wildCDF_measurable ν t)
    (wildCDF_mem ν t) (-b) (f x) |>.congr (ae_of_all _ (fun y=>by
      change exp (-b*(f y-f x))=exp (b*(f x-f y));congr 1;ring))
  have q:=integral_mono ((((integrable_const m).sub fi).const_mul b).add
    (integrable_const (1:ℝ)) |>.const_mul c) e (fun y=>by
      change c*(b*(m-f y)+1) ≤ exp (b*(f x-f y))
      apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le).trans_eq
      rw [←exp_add];congr 1;ring)
  erw [integral_const_mul,integral_add (((integrable_const m).sub fi).const_mul b)
    (integrable_const (1:ℝ)),integral_const_mul,integral_sub (integrable_const _) fi,
    integral_const,integral_const,measureReal_univ_eq_one,one_smul,one_smul] at q
  change c*(b*(m-m)+1)≤_ at q
  rw [sub_self,mul_zero,zero_add,mul_one] at q
  exact q

end SelfNormalized.WildCube.Information
end
end

/-! ## Exponential bound for a dependent Gaussian reference -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

def span (κ K:ℝ) := 1+π/4*sqrt (K/κ)
def cost (κ K B t:ℝ) := exp 1*(2*span κ K)^2*price B t
theorem cost_pos (κ K B t:ℝ) : 0<cost κ K B t:=by unfold cost span price;positivity

variable [NeZero p] {P Q:RowLaw p} {A:Mat p}

theorem reference_mgf (rep:Representation Q A) (sp:spectralBounds Q κ K) (kp:0<κ)
    (ku:κ≤K) (G:Transform p) (law:MeasurePreserving G.row (Q:Measure (Vec p))
      (P:Measure (Vec p))) (h:matching ν B) (tp:0≤t) (n:ℕ) (s:ℝ)
    (cap:|s| *cost κ K B t≤1) :
    (∫x,exp (s*(wildCDF ν t x-meanCDF ν n P t)) ∂sample P n) ≤
      exp (s^2*cost κ K B t) := by
  obtain ⟨m,r,mp,small,last,bd⟩:=steps kp ku
  change (m:ℝ)≤span κ K at bd
  have zp:0≤price B t:=by unfold price;positivity
  have mn:1≤(m:ℝ):=by exact_mod_cast mp
  have z:2*(m:ℝ) ≤ exp 1*(2*span κ K)^2 := by
    apply (show 2*(m:ℝ)≤2*span κ K by linarith).trans
    have w:1≤2*span κ K:=by linarith
    exact (le_self_pow₀ w (by decide:(2:ℕ)≠0)).trans (le_mul_of_one_le_left
      (sq_nonneg _) (Real.one_le_exp (by norm_num)))
  have cs:|2*((m:ℝ)*s)| *price B t≤1:=by
    rw [←mul_assoc,abs_mul,abs_of_nonneg (show 0≤2*(m:ℝ) by positivity)]
    rw [mul_comm _ |s|,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z zp) (abs_nonneg s)).trans cap
  apply (independent_mgf P n ν t s).trans
  have g:=G.sample_law law n
  have gg:MeasurePreserving (Prod.map G.map G.map) (twins (sample Q n)) (twins (sample P n)):=g.prod g
  have meas:Measurable (fun w:Rows n p × Rows n p=>
      exp (s*(wildCDF ν t w.1-wildCDF ν t w.2))) :=
    (measurable_const.mul (((wildCDF_measurable ν t).comp measurable_fst).sub
      ((wildCDF_measurable ν t).comp measurable_snd))).exp
  rw [←gg.map_eq,integral_map gg.measurable.aemeasurable meas.aestronglyMeasurable]
  apply (path_mgf G rep sp kp h tp n m mp s cs r small last).trans
  apply exp_le_exp.mpr
  rw [cost,←mul_assoc (2:ℝ) _ s,mul_pow _ s]
  have w:=pow_le_pow_left₀ (by positivity:0≤2*(m:ℝ))
    (mul_le_mul_of_nonneg_left bd (by norm_num)) 2
  linarith only [mul_le_mul_of_nonneg_right w
    (show 0≤exp 1*s^2*price B t by positivity)]

end SelfNormalized.WildCube.Information
end
end

/-! ## Relative entropy and the product density -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

variable {X:Type*} [MeasurableSpace X] {μ γ:Measure X} {D:ℝ}

/-- Finite relative entropy, expressed with an explicit nonnegative density.
The logarithm is integrated under the first measure. -/
def entropyLE (μ γ:Measure X) (D:ℝ) : Prop :=
  ∃ L:X→ℝ,Measurable L ∧ (∀x,0≤L x) ∧ Integrable L γ ∧
    μ=γ.withDensity (fun x=>ENNReal.ofReal (L x)) ∧
    Integrable (fun x=>log (L x)) μ ∧ (∫x,log (L x) ∂μ)≤D

theorem product_integral (r:Fin n→Measure X) [∀i,SigmaFinite (r i)]
    (L:X→ℝ) (il:∀ i,Integrable L (r i)) :
    Integrable (fun x:Fin n→X=>∏i,L (x i)) (Measure.pi r) ∧
    (∫ x:Fin n→X,∏i,L (x i) ∂Measure.pi r)=∏i,∫x,L x ∂r i := by
  let ms:Fin n→MeasureSpace X:=fun i=>⟨r i⟩
  let sf:=fun i=>inferInstanceAs (SigmaFinite (r i))
  exact ⟨@Integrable.fintype_prod_dep ℝ _ (Fin n) _ (fun _=>X) (fun _=>L) ms sf il,
    @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>X) (fun _=>L) ms sf⟩

theorem product_density [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (L:X→ℝ) (nn:∀x,0≤L x) (il:Integrable L γ)
    (eq:μ=γ.withDensity (fun x=>ENNReal.ofReal (L x))) (n:ℕ) :
    (Measure.pi (fun _:Fin n=>μ))=(Measure.pi (fun _:Fin n=>γ)).withDensity
      (fun x=>ENNReal.ofReal (∏i,L (x i))) := by
  apply Measure.pi_eq
  intro S m
  let r:=fun i=>γ.restrict (S i)
  have row (i:Fin n): μ (S i)=ENNReal.ofReal (∫ x,L x ∂r i):=by
    rw [eq,withDensity_apply _ (m i)]
    exact (ofReal_integral_eq_lintegral_ofReal il.integrableOn
      (ae_of_all _ nn)).symm
  haveI:∀i,SigmaFinite (r i):=by intro i;unfold r;infer_instance
  obtain ⟨fi,prod⟩:=product_integral r L (fun i=>il.integrableOn)
  rw [withDensity_apply _ (MeasurableSet.univ_pi m),Measure.restrict_pi_pi]
  change (∫⁻ x,ENNReal.ofReal (∏i,L (x i)) ∂Measure.pi r)=_
  rw [←ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ fun x=>Finset.prod_nonneg
    (fun i _=>nn _)),prod,ENNReal.ofReal_prod_of_nonneg
      (fun i _=>integral_nonneg nn)]
  exact Finset.prod_congr rfl fun i _=>(row i).symm

theorem marginal [IsProbabilityMeasure μ] (i:Fin n) :
    MeasurePreserving (fun x:Fin n→X=>x i) (Measure.pi fun _:Fin n=>μ) μ := by
  refine ⟨measurable_pi_apply _,?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS,←univ_pi_update_univ,Measure.pi_pi]
  have point (j:Fin n): μ (Function.update (fun _:Fin n=>univ) i S j)=
      if j=i then μ S else 1 := by
    by_cases e:j=i <;> simp [e,Function.update]
  simp only [point,Finset.prod_ite_eq',Finset.mem_univ,if_true]

end SelfNormalized.WildCube.Information
end
end

/-! ## Tensorization and the entropy inequality -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
variable {X:Type*} [MeasurableSpace X] {μ γ:Measure X} {D:ℝ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]

theorem entropyLE.sample (h:entropyLE μ γ D) (n:ℕ) :
    entropyLE (Measure.pi fun _:Fin n=>μ) (Measure.pi fun _:Fin n=>γ) (n*D) := by
  obtain ⟨L,ml,nn,il,eq,li,hi⟩:=h
  let Q:=Measure.pi (fun _:Fin n=>μ)
  let a:=fun i:Fin n=>fun x:Fin n→X=>log (L (x i))
  have m (i:Fin n):MeasurePreserving (fun x:Fin n→X=>x i) Q μ:=marginal i
  have lf:Measurable (fun x=>log (L x)):=ml.log
  have ai (i:Fin n):Integrable (a i) Q := ((m i).integrable_comp lf.aestronglyMeasurable).mpr li
  have aub (i:Fin n): (∫ x,a i x ∂Q)≤D := by
    change (∫ x,log (L (x i)) ∂Q)≤_
    rw [←integral_map (m i).measurable.aemeasurable lf.aestronglyMeasurable,(m i).map_eq]
    exact hi
  have lo:∀ᵐ x ∂μ,L x≠0:=by
    rw [eq,ae_withDensity_iff ml.ennreal_ofReal]
    exact ae_of_all _ (fun x ne ex=>ne (by simp [ex]))
  have lg:(fun x:Fin n→X=>log (∏i,L (x i)))=ᵐ[Q] (fun x=>∑i,a i x) := by
    have all:∀ᵐ x ∂Q,∀ i,L (x i)≠0:=ae_all_iff.mpr
      (fun i=>(m i).quasiMeasurePreserving.ae lo)
    filter_upwards [all] with x hx
    exact Real.log_prod _ _ (fun i _=>hx i)
  refine ⟨fun x=>∏i,L (x i),by fun_prop,fun _=>Finset.prod_nonneg (fun _ _=>nn _),
    (product_integral (fun _:Fin n=>γ) L (fun _=>il)).1,product_density L nn il eq n,
    (integrable_finset_sum _ (fun i _=>ai i)).congr lg.symm,?_⟩
  rw [integral_congr_ae lg,integral_finset_sum _ (fun i _=>ai i)]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>aub i)).trans_eq (by simp)

omit [IsProbabilityMeasure γ] in
theorem entropyLE.test (h:entropyLE μ γ D) {f:X→ℝ} (fi:Integrable f μ)
    (ei:Integrable (fun x=>exp (f x)) γ) :
    (∫x,f x ∂μ) ≤ D+(∫x,exp (f x) ∂γ)-1 := by
  obtain ⟨L,ml,nn,il,eq,li,hi⟩:=h
  let a:=fun x=>f x-log (L x)+1
  have ai:Integrable a μ:=(fi.sub li).add (integrable_const _)
  have m:Measurable (fun x=>ENNReal.ofReal (L x)):=ml.ennreal_ofReal
  have lt:∀ᵐ x ∂γ,ENNReal.ofReal (L x)<⊤:=ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)
  have q:(∫x,a x ∂μ) ≤ ∫x,exp (f x) ∂γ:=by
    rw [eq] at ai ⊢
    rw [integral_withDensity_eq_integral_toReal_smul m lt]
    apply integral_mono ((integrable_withDensity_iff_integrable_smul' m lt).mp ai) ei
    intro x
    change (ENNReal.ofReal (L x)).toReal • a x ≤ exp (f x)
    rw [ENNReal.toReal_ofReal (nn _),smul_eq_mul]
    rcases (nn x).eq_or_lt with e|pos
    · rw [←e,zero_mul];exact (exp_pos _).le
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x-log (L x))) (nn x)).trans_eq
    rw [Real.exp_sub,Real.exp_log pos]
    field_simp
  unfold a at q
  erw [integral_add (fi.sub li) (integrable_const (1:ℝ)),integral_sub fi li,
    integral_const,measureReal_univ_eq_one,one_smul] at q
  linarith only [hi,q]

end SelfNormalized.WildCube.Information
end
end

/-! ## Changing the sampling law in a tail bound -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
variable {X:Type*} [MeasurableSpace X] {μ γ:Measure X} {D:ℝ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]

theorem entropy_event (h:entropyLE μ γ D) {E:Set X} (me:MeasurableSet E)
    (c:ℝ) {g:X→ℝ} (gi:Integrable g γ) (ge:∀x,0≤g x)
    (dom:∀x∈E,exp c≤g x) (budget:(∫x,g x ∂γ)≤2) :
    c*μ.real E ≤ D+2 := by
  let f:=E.indicator fun _=>c
  have fi:Integrable f μ:=(integrable_const _).indicator me
  have sw (x): exp (f x)≤1+g x := by
    unfold f
    by_cases a:x∈E
    · rw [indicator_of_mem a]
      exact (dom x a).trans (le_add_of_nonneg_left zero_le_one)
    rw [indicator_of_not_mem a,Real.exp_zero]
    exact le_add_of_nonneg_right (ge x)
  have i:= (integrable_const (1:ℝ)).add gi
  have ei:Integrable (fun x=>exp (f x)) γ :=by
    apply i.mono' (Measurable.aestronglyMeasurable ((measurable_const.indicator me).exp))
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact sw x
  have q:=integral_mono ei i sw
  erw [integral_add (integrable_const (1:ℝ)) gi,integral_const,
    measureReal_univ_eq_one,one_smul] at q
  have w:=h.test fi ei
  unfold f at w
  rw [integral_indicator me,setIntegral_const,smul_eq_mul] at w
  linarith only [w,q,budget]

theorem transfer (h:entropyLE μ γ D) {f:X→ℝ} {a C e:ℝ} (cp:0<C)
    (ep:0<e) (eu:e≤1) (mf:Measurable f) (fr:∀x,f x∈Icc (0:ℝ) 1)
    (mgf:∀s:ℝ, |s| *C≤1 → (∫x,exp (s*(f x-a)) ∂γ)≤exp (s^2*C)) :
    e^2*μ.real {x|e≤|f x-a|} ≤ 4*C*(D+2) := by
  let s:=e/(2*C)
  let c:=e^2/(4*C)
  have sp:0<s:=by unfold s;positivity
  have cap:|s| *C≤1:=by
    rw [abs_of_pos sp,show s*C=e/2 by unfold s;field_simp;ring];linarith
  have sc:s^2*C=c:=by unfold s c;field_simp;ring
  have se:s*e=c+c:=by unfold s c;field_simp;ring
  let g:=fun b x=>exp (b*(f x-a)-c)
  have ig(b): Integrable (g b) γ := by
    simp only [g,Real.exp_sub]
    exact (exp_int mf fr b a).div_const _
  have bg (b:ℝ) (hb:|b|=|s|): (∫x,g b x ∂γ)≤1 := by
    have h1 := mgf b (by rw [hb];exact cap)
    rw [←sq_abs b,hb,sq_abs,sc] at h1
    simp only [g,Real.exp_sub]
    rw [integral_div]
    exact div_le_one_of_le₀ h1 (exp_pos _).le
  let E:={x|e≤|f x-a|}
  have mE:MeasurableSet E:=measurableSet_le measurable_const (mf.sub_const _).abs
  have q: c*μ.real E ≤ D+2:=by
    refine entropy_event h mE c ((ig s).add (ig (-s)))
      (fun x=>add_nonneg (exp_pos _).le (exp_pos _).le) ?_ ?_
    · intro x hx
      change e≤|f x-a| at hx
      change exp c≤exp (s*(f x-a)-c)+exp (-s*(f x-a)-c)
      rcases le_abs.mp hx with v|v
      · apply le_add_of_le_of_nonneg _ (exp_pos _).le
        apply exp_le_exp.mpr
        linarith only [se,mul_le_mul_of_nonneg_left v sp.le]
      · apply le_add_of_nonneg_of_le (exp_pos _).le
        apply exp_le_exp.mpr
        linarith only [se,mul_le_mul_of_nonneg_left v sp.le]
    · simp only [Pi.add_apply]
      rw [integral_add (ig _) (ig _)]
      linarith only [bg s rfl,bg (-s) (abs_neg s)]
  unfold c at q
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at q
  exact q.trans_eq (mul_comm ..)

end SelfNormalized.WildCube.Information
end
end

/-! ## A coverage comparison using an external law -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open Replica EmpiricalCube
section
variable [NeZero p] {P Q:RowLaw p}

/-- The deterministic centering law Q can differ from the sampling law P. -/
theorem external_bracket {a l r e b v k : ℝ}
    (ml : meanCDF ν n Q l ≤ a-e) (mr : a+e ≤ meanCDF ν n Q r)
    (pl : a + k - rectangleMass P n (cube l) ≤ b)
    (pr : rectangleMass P n (cube r) - (a+k) ≤ b)
    (vl : (sample P n).real (away ν n Q l e) ≤ v)
    (vr : (sample P n).real (away ν n Q r e) ≤ v) :
    |signedError ν n P a - k| ≤ b + 2*v := by
  let μ := sample P n
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let bad := away ν n Q l e ∪ away ν n Q r e
  let A := {x : Rows n p | wildSingle ν .absolute x a}
  let B := fun t : ℝ => {x : Rows n p | maximum .absolute x ≤ t}
  have mb : μ.real bad ≤ v+v := (measureReal_union_le ..).trans (add_le_add vl vr)
  have bc (x : Rows n p) (ok : x ∉ bad) : l ≤ fitted ν a x ∧ fitted ν a x ≤ r := by
    have L : |wildCDF ν l x - meanCDF ν n Q l| < e := lt_of_not_ge (fun h => ok (Or.inl h))
    have R : |wildCDF ν r x - meanCDF ν n Q r| < e := lt_of_not_ge (fun h => ok (Or.inr h))
    exact cutoff_bracket ν x (by linarith only [(abs_lt.mp L).2,ml])
      (by linarith only [(abs_lt.mp R).1,mr])
  have inc1 : B l ⊆ A ∪ bad := by
    intro x hx
    by_cases g : x ∈ bad
    · exact Or.inr g
    exact Or.inl (le_trans hx (bc x g).1)
  have inc2 : A ⊆ B r ∪ bad := by
    intro x hx
    by_cases g : x ∈ bad
    · exact Or.inr g
    exact Or.inl (le_trans hx (bc x g).2)
  have box (t) : rectangleMass P n (cube t) = μ.real (B t) := by
    have eq : {x : Rows n p | (fun j => component x j) ∈ cube t} = B t := by
      ext x
      simp only [B,cube,mem_setOf_eq,maximum_le_iff,coordScore]
    exact congrArg μ.real eq
  have low := (measureReal_mono (μ:=μ) inc1).trans (measureReal_union_le ..)
  have high := (measureReal_mono (μ:=μ) inc2).trans (measureReal_union_le ..)
  rw [box] at pl pr
  change |μ.real A - a - k| ≤ _
  exact abs_le.mpr ⟨by linarith only [low,mb,pl],by linarith only [high,mb,pr]⟩

theorem external_buffer {a l r e b v : ℝ}
    (ml : meanCDF ν n Q l ≤ a-e) (mr : a+e ≤ meanCDF ν n Q r)
    (pl : a - rectangleMass P n (cube l) ≤ b)
    (pr : rectangleMass P n (cube r) - a ≤ b)
    (vl : (sample P n).real (away ν n Q l e) ≤ v)
    (vr : (sample P n).real (away ν n Q r e) ≤ v) :
    |signedError ν n P a| ≤ b + 2*v := by
  simpa only [sub_zero] using external_bracket (k:=0) ml mr
    (by simpa only [add_zero] using pl) (by simpa only [add_zero] using pr) vl vr

end

theorem comparison [NeZero p] (P Q U : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {C J L e : ℝ} (ep : 0 < η) (eu : η < 1/2)
    (cp : 0 < C) (jp : 0 < J) (lp : 0 < L) (epos : 0 < e)
    (std : standardRows U) (fac : ∀ i j, (∑ l, A i l*A j l) = correl U i j)
    (G : ∀ t, curve A t ∈ Icc (η/2) (1-η/2) → |rectangleMass P n (cube t) - curve A t| ≤ C*e)
    (mean : ∀ t, curve A t ∈ Icc (η/2) (1-η/2) →
      |meanCDF ν n Q t - curve A t| ≤ J*e)
    (V : ∀t, curve A t ∈ Icc (η/2) (1-η/2) → e≤1 →
      (sample P n).real (away ν n Q t e) ≤ L*e) :
    uniformError P (wildSingle (n:=n) ν .absolute) η ≤
      (C + (J+1) + 2*L + 2*(J+1)/η)*e := by
  let W := C + (J+1) + 2*L
  have wp : 0 < W := by unfold W;positivity
  have hp := half_pos ep
  apply (uniform_iff ep eu P).mpr
  intro a ha
  let δ := (J+1)*e
  have dp : 0 < δ := by unfold δ; positivity
  by_cases small : δ ≤ η/2
  · let l := factorRadius A (a-δ)
    let u := factorRadius A (a+δ)
    have il : a-δ ∈ Icc (η/2) (1-η/2) := ⟨by linarith [ha.1],by linarith [ha.2]⟩
    have iu : a+δ ∈ Icc (η/2) (1-η/2) := ⟨by linarith [ha.1],by linarith [ha.2]⟩
    have fl : curve A l = a-δ := reference_level U A std fac hp il
    have fu : curve A u = a+δ := reference_level U A std fac hp iu
    have cl : curve A l ∈ Icc (η/2) (1-η/2) := fl.symm ▸ il
    have cu : curve A u ∈ Icc (η/2) (1-η/2) := fu.symm ▸ iu
    have ml := (abs_le.mp (mean l cl)).2
    have mu := (abs_le.mp (mean u cu)).1
    rw [fl] at ml
    rw [fu] at mu
    have low : meanCDF ν n Q l ≤ a-e := by
      unfold δ at ml;linarith only [ml]
    have high : a+e ≤ meanCDF ν n Q u := by
      unfold δ at mu;linarith only [mu]
    have gl := (abs_le.mp (G l cl)).1
    have gu := (abs_le.mp (G u cu)).2
    rw [fl] at gl
    rw [fu] at gu
    have v (t : ℝ) (ct : curve A t ∈ Icc (η/2) (1-η/2)) :
        (sample P n).real (away ν n Q t e) ≤ L*e := by
      apply V t ct
      unfold δ at small
      linarith only [small,eu,mul_pos jp epos]
    apply (external_buffer (b:=C*e+δ) low high (by linarith only [gl]) (by linarith only [gu])
      (v l cl) (v u cu)).trans
    have eq : C*e+δ+2*(L*e) = W*e := by unfold W δ; ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) epos.le
  · letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
    let E := {x : Rows n p | wildSingle ν .absolute x a}
    have unit : |(sample P n).real E - a| ≤ 1 := by
      have lo : 0 ≤ (sample P n).real E := measureReal_nonneg
      have hi : (sample P n).real E ≤ 1 := measureReal_le_one
      exact abs_le.mpr ⟨by linarith [ha.2],by linarith [ha.1]⟩
    have one : 1 ≤ 2*(J+1)/η*e := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ep]
      unfold δ at small
      linarith
    exact unit.trans (one.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left wp.le) epos.le))

end SelfNormalized.WildCube.Information
end
end

/-! ## Crossing probabilities at central radii -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open EmpiricalCube Replica
variable {M β b ρ S e d:ℝ} {P Q:RowLaw p} {A:Mat p}
def factor (κ K B η:ℝ) := 4*(exp 1*(2*span κ K)^2*scaleFactor K B η)

theorem factor_pos (κ K B η:ℝ) : 0<factor κ K B η:=by
  unfold factor span scaleFactor;positivity

def budget (B d:ℝ) (n p:ℕ) := ((n:ℝ)*d+2)*(decay B p)^2

/-- The cost of changing the sampling law is paid only for a cutoff crossing. -/
theorem crossing {R:RowLaw p} [NeZero n] [NeZero p] (wt:matching ν B)
    (kp:0<κ) (ku:κ≤K) (hp:0<η) (data:Data S M κ K b ρ n P)
    (fac:∀i j,(∑k,A i k*A j k)=correl P i j)
    (ref:Representation Q A) (ent:entropyLE (R:Measure (Vec p)) (Q:Measure (Vec p)) d)
    (dn:0≤d) (ep:0<e) (eu:e≤1) (dim:budget B d n p≤e^3)
    (cent:curve A t ∈ Icc η (1-η)) :
    (sample R n).real (away ν n Q t e) ≤ factor κ K B η*e := by
  have cr:correl Q=correl P := by
    ext i j
    exact (ref.gram i j).symm.trans (fac i j)
  have sp:spectralBounds Q κ K:=by rw [spectralBounds,cr];exact data.spectrum
  have tp:=radius_nonneg hp cent
  letI:IsProbabilityMeasure (sample R n):=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure (sample Q n):=Measure.pi.instIsProbabilityMeasure _
  have q:entropyLE (sample R n) (sample Q n) ((n:ℝ)*d):=ent.sample n
  have mgf:=reference_mgf ref sp kp ku (P:=Q) ⟨fun _=>id,fun _=>measurable_id⟩
    (MeasurePreserving.id _) wt tp n
  have res:=transfer q (cost_pos κ K B t) ep eu (wildCDF_measurable ν t)
    (wildCDF_mem ν t) mgf
  have z:=price_decay data fac (kp.trans_le ku) hp cent (B:=B)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ep)
  apply res.trans
  calc
    _ ≤ factor κ K B η*budget B d n p := by
      unfold factor budget cost
      have w:=mul_le_mul_of_nonneg_left z (show 0≤
        4*exp 1*(2*span κ K)^2*((n:ℝ)*d+2) by positivity)
      linarith only [w]
    _ ≤ _ := (mul_le_mul_of_nonneg_left dim (factor_pos ..).le).trans_eq (by ring)

theorem gaussian_input [NeZero n] (data:Data S M κ K b ρ n P)
    (fac:∀i j,(∑k,A i k*A j k)=correl P i j)
    (ref:Representation Q A) (kp:0<κ) (T:ℝ) :
    Data T 3 κ K (cutoffB κ) boundGap n Q := by
  have cr:correl Q=correl P := by
    ext i j
    exact (ref.gram i j).symm.trans (fac i j)
  have sp:spectralBounds Q κ K:=by rw [spectralBounds,cr];exact data.spectrum
  have std:standardRows Q:=by
    intro i
    refine ⟨?_,by rw [cr];exact (data.std i).2⟩
    have h:=gaussian_reflected ref
    have eq := integral_map (μ:=(Q:Measure (Vec p))) h.measurable.aemeasurable
      (measurable_pi_apply i).aestronglyMeasurable
    rw [h.map_eq] at eq
    simp only [Pi.neg_apply,integral_neg] at eq
    linarith only [eq]
  exact gaussian_data ref std sp kp T n

end SelfNormalized.WildCube.Information
end
end

/-! ## Coverage under a relative entropy bound -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open EmpiricalCube Replica
variable {M β b ρ S e d:ℝ} {P Q:RowLaw p} {A:Mat p}

/-- Relative entropy from P to the centered Gaussian law with the same
correlation. Only the comparison law is required to be Gaussian. -/
def GaussianEntropy (P:RowLaw p) (d:ℝ) : Prop :=
  ∃ (Q:RowLaw p) (A:Mat p),Representation Q A ∧
    (∀i j,(∑k,A i k*A j k)=correl P i j) ∧
    entropyLE (P:Measure (Vec p)) (Q:Measure (Vec p)) d

def rate (z:Bool) (n p:ℕ) := if z then target n p else relaxed n p

theorem rate_lower (z:Bool) (n p:ℕ) [NeZero n] [NeZero p] :
    target n p ≤ rate z n p := by
  have lp:0≤ell p:=add_nonneg zero_le_one (log_nonneg (by exact_mod_cast NeZero.pos p))
  cases z
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (pow_nonneg lp 3)) (Nat.cast_nonneg n)
  · exact le_rfl

theorem population (h:Parameters ν B η β M κ K b ρ) (z:Bool) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:RowLaw p) (A:Mat p),
      Data S M κ K b ρ n P → (∀i j,(∑k,A i k*A j k)=correl P i j) →
      (z=true → RetainedJoin.third P) →
      ∀t,|rectangleMass P n (cube t)-curve A t|≤C*rate z n p := by
  have kp:=h.lower.trans_le h.ordered
  cases z
  · obtain ⟨C,S,cp,sp,pop⟩:=deterministic_cube h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
    exact ⟨C,S,cp,sp,fun n p _ _ P A data fac _ t=>pop n p P A data fac t⟩
  · obtain ⟨C,S,cp,sp,pop⟩:=zero_rate h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
    exact ⟨C,S,cp,sp,fun n p _ _ P A data fac third t=>
      pop n p P A data fac (third rfl) _ (cube_rectangle t)⟩

/-- Quantitative bound with arbitrary nonnegative one-row entropy cost d.
The bound applies to the exact left quantile of the ordinary centered
single wild bootstrap, including all coordinates. -/
theorem entropy_coverage (h:Parameters ν B η β M κ K b ρ) (z:Bool) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:RowLaw p) (d e:ℝ),
      Data S M κ K b ρ n P → (z=true → RetainedJoin.third P) →
      GaussianEntropy P d → 0≤d → rate z n p≤e → budget B d n p≤e^3 →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*e := by
  have ep:=h.eta_pos
  have hp:=half_pos ep
  obtain ⟨C,S,cp,sp,pop⟩:=population h z
  obtain ⟨J,T,jp,_,bias⟩:=q_gaussian_bias
    (gaussian_parameters h.weights hp (by linarith [h.eta_lt]) h.lower h.ordered)
  let L:=factor κ K B (η/2)
  have lp:0<L:=factor_pos ..
  refine ⟨C+(J+1)+2*L+2*(J+1)/η,S,by positivity,sp,?_⟩
  intro n p _ _ P d e data third ent dn re dim
  obtain ⟨Q,A,ref,fac,kl⟩:=ent
  have low:target n p≤e:=(rate_lower z n p).trans re
  have epos:=(target_pos n p).trans_le low
  apply comparison P Q P A ep h.eta_lt cp jp lp epos data.std fac
  · intro t _
    exact (pop n p P A data fac third t).trans (mul_le_mul_of_nonneg_left re cp.le)
  · intro t ct
    exact (bias n p Q A (gaussian_input data fac ref h.lower T) ref t ct).trans
      (mul_le_mul_of_nonneg_left low jp.le)
  · intro t ct eu
    exact crossing h.weights h.lower h.ordered hp data fac ref kl dn epos eu dim ct

end SelfNormalized.WildCube.Information
end
end

/-! ## Changing entries of the fitted sample -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open EmpiricalCube
variable {P R:RowLaw p} {m:ℝ}

/-- Cost is the expected number of unequal coordinates of a coupled pair
of rows. The unequal coordinates may depend on both rows. -/
def changes (x y:Vec p) : ℝ :=
  ∑j:Fin p, if x j=y j then (0:ℝ) else 1

theorem changes_bound (x y:Vec p) : changes x y∈Icc (0:ℝ) p := by
  constructor
  · exact Finset.sum_nonneg (fun _ _=>by split <;>norm_num)
  apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _:Fin p=>(1:ℝ))
    (fun i _=>show (if x i=y i then (0:ℝ) else 1) ≤ 1 by split <;> norm_num)).trans_eq
  simp

theorem changes_m : Measurable (fun w:Vec p × Vec p=>changes w.1 w.2) := by
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop))
    measurable_const measurable_const

def Coupled (P R:RowLaw p) (m:ℝ) : Prop :=
  ∃ μ:Measure (Vec p × Vec p),IsProbabilityMeasure μ ∧
    MeasurePreserving Prod.fst μ (P:Measure (Vec p)) ∧
    MeasurePreserving Prod.snd μ (R:Measure (Vec p)) ∧
    (∫w,changes w.1 w.2 ∂μ) ≤ m

variable [NeZero p]

theorem move_column (h:matching ν B) (tp:0≤t)
    (x y:Rows n p) (j:Fin p) (ag:∀i k,k≠j→x i k=y i k) :
    |wildCDF ν t x-wildCDF ν t y|≤price B t := by
  have eq:skipCDF 1 ν t j x=skipCDF 1 ν t j y:=by
    have z (k:Fin p) (e:(1:Mat p) k j=0) :
        (fun i=>x i k)=(fun i=>y i k) := by
      have ne:k≠j:=by intro a;subst k;simp at e
      exact funext (fun i=>ag i k ne)
    unfold skipCDF
    congr 1
    ext w
    simp only [avoid,mem_setOf_eq]
    exact ⟨fun a k e=>(z k e) ▸ a k e,fun a k e=>(z k e).symm ▸ a k e⟩
  have a:=skip_bound h (identity_load p) j tp x
  have b:=skip_bound h (identity_load p) j tp y
  exact abs_le.mpr ⟨by linarith only [eq,a.2,b.1],by linarith only [eq,a.1,b.2]⟩

theorem move_array (h:matching ν B) (tp:0≤t) (x y:Rows n p) :
    |wildCDF ν t x-wildCDF ν t y|≤(∑i,changes (x i) (y i))*price B t := by
  classical
  let z := fun S:Finset (Fin p)=>fun i:Fin n=>fun j:Fin p=>if j∈S then y i j else x i j
  let d:=fun j:Fin p=>∑i:Fin n,if x i j=y i j then (0:ℝ) else 1
  have all (S:Finset (Fin p)) :
      |wildCDF ν t x-wildCDF ν t (z S)|≤(∑j∈S,d j)*price B t:=by
    induction S using Finset.induction with
    | empty => simp [z]
    | @insert j S ne ih =>
      have w:|wildCDF ν t (z S)-wildCDF ν t (z (insert j S))|≤d j*price B t:=by
        by_cases eq:∀i,x i j=y i j
        · have zz:z S=z (insert j S):=by
            ext i k
            by_cases e:k=j
            · simp [e,z,eq]
            simp [z,e]
          simp [zz,d,eq]
        push_neg at eq
        obtain ⟨i,hi⟩:=eq
        have top:1≤d j:=by
          have a:=Finset.single_le_sum (s:=Finset.univ)
            (f:=fun i=>if x i j=y i j then (0:ℝ) else 1)
            (fun _ _=>by dsimp only;split <;> norm_num) (Finset.mem_univ i)
          simpa only [if_neg hi] using a
        exact (move_column h tp _ _ j (fun i k e=>by simp [z,e])).trans
          (le_mul_of_one_le_left (by unfold price;positivity) top)
      rw [Finset.sum_insert ne,add_comm,add_mul]
      exact (abs_sub_le _ _ _).trans (add_le_add ih w)
  have eq:z Finset.univ=y:=by ext; simp [z]
  have q:=all Finset.univ
  rw [eq] at q
  unfold changes
  rw [Finset.sum_comm]
  exact q

end SelfNormalized.WildCube.Information
end
end

/-! ## A coupled pair of row laws -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open EmpiricalCube Replica
variable {P R Q:RowLaw p} {m e:ℝ}

theorem count_cost {μ:Measure (Vec p × Vec p)} [IsProbabilityMeasure μ]
    (cm:(∫w,changes w.1 w.2 ∂μ)≤m) (n:ℕ) :
    let F:=fun z:Fin n→Vec p × Vec p=>∑i,changes (z i).1 (z i).2
    let ξ:=Measure.pi fun _:Fin n=>μ
    Integrable F ξ ∧ (∫z,F z ∂ξ)≤(n:ℝ)*m := by
  intro F ξ
  let a:=fun w:Vec p × Vec p=>changes w.1 w.2
  have ai:Integrable a μ:=by
    apply (integrable_const (p:ℝ)).mono' changes_m.aestronglyMeasurable
    filter_upwards with w
    have b:=changes_bound w.1 w.2
    rw [Real.norm_eq_abs,abs_of_nonneg b.1]
    exact b.2
  have ii (i:Fin n) : Integrable (fun z=>a (z i)) ξ:=
    ((marginal (μ:=μ) i).integrable_comp changes_m.aestronglyMeasurable).mpr ai
  have ub(i:Fin n):(∫z,a (z i) ∂ξ)≤m:=by
    have mi:=marginal (μ:=μ) i
    rw [←integral_map mi.measurable.aemeasurable changes_m.aestronglyMeasurable,mi.map_eq]
    exact cm
  refine ⟨integrable_finset_sum _ (fun i _=>ii i),?_⟩
  change (∫z,∑i,a (z i) ∂ξ)≤_
  rw [integral_finset_sum _ (fun i _=>ii i)]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>ub i)).trans_eq (by simp)

theorem move_cross [NeZero p] (h:matching ν B) (tp:0≤t) (ep:0<e)
    (pair:Coupled P R m) (n:ℕ) (Q:RowLaw p) :
    e*(sample P n).real (away ν n Q t e) ≤
      e*(sample R n).real (away ν n Q t (e/2))+2*price B t*((n:ℝ)*m) := by
  obtain ⟨μ,mi,fst,snd,cm⟩:=pair
  let ξ:=Measure.pi fun _:Fin n=>μ
  let X:=fun z:Fin n→Vec p × Vec p=>fun i=>(z i).1
  let Y:=fun z:Fin n→Vec p × Vec p=>fun i=>(z i).2
  let a:=fun z:Fin n→Vec p × Vec p=>∑i,changes (z i).1 (z i).2
  have hx:MeasurePreserving X ξ (sample P n):=measurePreserving_pi _ _ (fun _=>fst)
  have hy:MeasurePreserving Y ξ (sample R n):=measurePreserving_pi _ _ (fun _=>snd)
  have ms (u):MeasurableSet (away ν n Q t u):=
    measurableSet_le measurable_const ((wildCDF_measurable ν t).sub_const _).abs
  let E:=X ⁻¹' away ν n Q t e
  let F:=Y ⁻¹' away ν n Q t (e/2)
  have me:MeasurableSet E:=(ms _).preimage hx.measurable
  have mf:MeasurableSet F:=(ms _).preimage hy.measurable
  letI:IsProbabilityMeasure ξ:=Measure.pi.instIsProbabilityMeasure _
  have ie:=(integrable_const (μ:=ξ) e).indicator me
  have jf:=(integrable_const (μ:=ξ) e).indicator mf
  have ai:Integrable a ξ:=(count_cost cm n).1
  have pr:0≤2*price B t:=by unfold price;positivity
  have inc (z): E.indicator (fun _=>e) z ≤
      F.indicator (fun _=>e) z + 2*price B t*a z := by
    have nn:0≤2*price B t*a z:=mul_nonneg pr (Finset.sum_nonneg
      (fun i _=>(changes_bound ..).1))
    by_cases q:z∈E
    · rw [indicator_of_mem q]
      by_cases v:z∈F
      · rw [indicator_of_mem v];exact le_add_of_nonneg_right nn
      rw [indicator_of_not_mem v]
      have u:|wildCDF ν t (Y z)-meanCDF ν n Q t|<e/2:=lt_of_not_ge v
      have d:=move_array h tp (X z) (Y z)
      change _ ≤ a z*price B t at d
      change e≤|wildCDF ν t (X z)-meanCDF ν n Q t| at q
      linarith only [q,u,d,abs_sub_le (wildCDF ν t (X z)) (wildCDF ν t (Y z)) (meanCDF ν n Q t)]
    rw [indicator_of_not_mem q]
    exact add_nonneg (indicator_nonneg (fun _ _=>ep.le) _) nn
  have b:=integral_mono ie (jf.add (ai.const_mul (2*price B t))) inc
  erw [integral_add jf (ai.const_mul _),integral_const_mul,integral_indicator me,
    integral_indicator mf,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at b
  have xe:ξ.real E=(sample P n).real (away ν n Q t e):=
    congrArg ENNReal.toReal (hx.measure_preimage (ms e).nullMeasurableSet)
  have yf:ξ.real F=(sample R n).real (away ν n Q t (e/2)):=
    congrArg ENNReal.toReal (hy.measure_preimage (ms _).nullMeasurableSet)
  rw [xe,yf,mul_comm _ e,mul_comm _ e] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (count_cost cm n).2 pr))

end SelfNormalized.WildCube.Information
end
end

/-! ## Combining changes of entries and changes of measure -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open EmpiricalCube Replica
variable {M β b ρ S e d m:ℝ} {P R Q:RowLaw p} {A:Mat p}

def editBudget (B m:ℝ) (n p:ℕ) := (n:ℝ)*m*(decay B p)^2

/-- The intermediate row R has finite relative entropy. Its own covariance
need not match that of the data. Only the reference Q must have that covariance. -/
def Near (P:RowLaw p) (d m:ℝ) : Prop :=
  ∃ (R Q:RowLaw p) (A:Mat p), Representation Q A ∧
    (∀i j,(∑k,A i k*A j k)=correl P i j) ∧ Coupled P R m ∧
    entropyLE (R:Measure (Vec p)) (Q:Measure (Vec p)) d

theorem near_crossing {U:RowLaw p} [NeZero n] [NeZero p] (wt:matching ν B)
    (kp:0<κ) (ku:κ≤K) (hp:0<η) (data:Data S M κ K b ρ n U)
    (fac:∀i j,(∑k,A i k*A j k)=correl U i j) (pair:Coupled P R m)
    (ref:Representation Q A) (ent:entropyLE (R:Measure (Vec p)) (Q:Measure (Vec p)) d)
    (dn:0≤d) (mn:0≤m) (ep:0<e) (eu:2*e≤1)
    (dim:budget B d n p≤e^3) (few:editBudget B m n p≤e^2)
    (cent:curve A t ∈ Icc η (1-η)) :
    (sample P n).real (away ν n Q t (2*e)) ≤
      (factor κ K B η+scaleFactor K B η)*(2*e) := by
  have ub:=crossing wt kp ku hp data fac ref ent dn ep (by linarith) dim cent
  have cp:=move_cross wt (radius_nonneg hp cent) (by positivity:0<2*e) pair n Q
  rw [mul_div_cancel_left₀ _ (by norm_num:(2:ℝ)≠0)] at cp
  have pr:=price_decay data fac (kp.trans_le ku) hp cent (B:=B)
  have sc:0<scaleFactor K B η:=by unfold scaleFactor;positivity
  have fp:=factor_pos κ K B η
  have aux : price B t*((n:ℝ)*m) ≤ scaleFactor K B η*e^2 := by
    apply (mul_le_mul_of_nonneg_right pr (by positivity : 0≤(n:ℝ)*m)).trans
    exact (le_of_eq (by unfold editBudget;ring :
      scaleFactor K B η*(decay B p)^2*(n*m) = scaleFactor K B η*editBudget B m n p)).trans
        (mul_le_mul_of_nonneg_left few sc.le)
  apply le_of_mul_le_mul_left _ (by positivity:0<2*e)
  linarith only [cp,aux,mul_le_mul_of_nonneg_left ub ep.le,mul_pos fp (sq_pos_of_pos ep),
    mul_pos sc (sq_pos_of_pos ep)]

theorem near_coverage (h:Parameters ν B η β M κ K b ρ) (z:Bool) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:RowLaw p) (d m e:ℝ),
      Data S M κ K b ρ n P → (z=true → RetainedJoin.third P) →
      Near P d m → 0≤d → 0≤m → rate z n p≤e → budget B d n p≤e^3 →
      editBudget B m n p≤e^2 →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*e := by
  have ep:=h.eta_pos
  have hp:=half_pos ep
  obtain ⟨C,S,cp,sp,pop⟩:=population h z
  obtain ⟨J,T,jp,_,bias⟩:=q_gaussian_bias
    (gaussian_parameters h.weights hp (by linarith [h.eta_lt]) h.lower h.ordered)
  let L:=factor κ K B (η/2)+scaleFactor K B (η/2)
  have lp:0<L:=add_pos (factor_pos ..) (by unfold scaleFactor;positivity)
  refine ⟨(C+(J+1)+2*L+2*(J+1)/η)*2,S,by positivity,sp,?_⟩
  intro n p _ _ P d m e data third ent dn mn re dim few
  obtain ⟨R,Q,A,ref,fac,pair,kl⟩:=ent
  have low:target n p≤e:=(rate_lower z n p).trans re
  have epos:=(target_pos n p).trans_le low
  have ee:e≤2*e:=by linarith
  rw [mul_assoc]
  apply comparison P Q P A ep h.eta_lt cp jp lp (show 0<2*e by positivity) data.std fac
  · intro t _
    exact (pop n p P A data fac third t).trans (mul_le_mul_of_nonneg_left (re.trans ee) cp.le)
  · intro t ct
    exact (bias n p Q A (gaussian_input data fac ref h.lower T) ref t ct).trans
      (mul_le_mul_of_nonneg_left (low.trans ee) jp.le)
  · intro t ct eu
    exact near_crossing h.weights h.lower h.ordered hp data fac pair ref kl dn mn epos eu dim few ct


end SelfNormalized.WildCube.Information
end
end

/-! ## A sufficient dimension condition -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open EmpiricalCube Replica
variable {M β b ρ d m:ℝ} {P Q:RowLaw p} {A:Mat p}

theorem entropy_self {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ] :
    entropyLE μ μ 0 := by
  refine ⟨fun _=>1,measurable_const,fun _=>zero_le_one,integrable_const _,?_,?_,?_⟩ <;>simp

theorem coupled_self (P:RowLaw p) : Coupled P P 0 := by
  let f:=fun x:Vec p=>(x,x)
  let g:MeasurePreserving f (P:Measure (Vec p)) ((P:Measure (Vec p)).map f) :=
    ⟨by unfold f;fun_prop,rfl⟩
  refine ⟨(P:Measure (Vec p)).map f,isProbabilityMeasure_map (μ:=(P:Measure (Vec p))) g.measurable.aemeasurable,⟨measurable_fst,?_⟩,
    ⟨measurable_snd,?_⟩,?_⟩
  · rw [Measure.map_map measurable_fst g.measurable]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd g.measurable]
    exact Measure.map_id
  · rw [integral_map g.measurable.aemeasurable changes_m.aestronglyMeasurable]
    simp [changes,f]

theorem GaussianEntropy.near (a:GaussianEntropy P d) : Near P d 0 := by
  obtain ⟨Q,A,rep,fac,ent⟩:=a
  exact ⟨P,Q,A,rep,fac,coupled_self P,ent⟩

theorem near_by_changes (c:Coupled P Q m) (g:Representation Q A)
    (fac:∀i j,(∑k,A i k*A j k)=correl P i j) : Near P 0 m :=
  ⟨Q,Q,A,g,fac,c,entropy_self _⟩

/-- The allowed discrepancy is in units of a single row. -/
def admissible (B d m:ℝ) (n p:ℕ) :=
  (n:ℝ)^3*(n*(d+m)+2) ≤ (p:ℝ)^(slope B)

theorem dimension [NeZero n] [NeZero p] (dn:0≤d) (mn:0≤m)
    (dim:admissible B d m n p) (z:Bool) :
    budget B d n p ≤ (rate z n p)^3 ∧ editBudget B m n p ≤ (rate z n p)^2 := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have np1:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have floor:1/(n:ℝ)≤rate z n p:=((q_floor n p).trans (q_budget n p)).trans (rate_lower z n p)
  have id:(decay B p)^2 = ((p:ℝ)^(slope B))⁻¹:=by
    rw [decay,exponent,sq,←exp_add,rpow_def_of_pos pp,←exp_neg]
    congr 1;ring
  have ub: ((n:ℝ)*(d+m)+2)*(decay B p)^2 ≤ (1/(n:ℝ))^3:=by
    rw [id,←div_eq_mul_inv,div_pow,one_pow,div_le_div_iff₀ (by positivity)
      (pow_pos np _),one_mul,mul_comm]
    exact dim
  constructor
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) floor 3)
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg np.le mn] :
      (n:ℝ)*d+2≤n*(d+m)+2) (sq_nonneg _)).trans ub
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) floor 2)
    have w:1/(n:ℝ)≤1:=by rw [div_le_iff₀ np];linarith
    apply le_trans _ (pow_le_pow_of_le_one (by positivity) w (show 2≤3 by decide))
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg np.le dn] :
      (n:ℝ)*m≤n*(d+m)+2) (sq_nonneg _)).trans ub

theorem high_dimension (h:Parameters ν B η β M κ K b ρ) (z:Bool) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:RowLaw p) (d m:ℝ),
      Data S M κ K b ρ n P → (z=true → RetainedJoin.third P) →
      Near P d m → 0≤d → 0≤m → admissible B d m n p →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*rate z n p := by
  obtain ⟨C,S,cp,sp,H⟩:=near_coverage h z
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P d m data skew close dn mn dim
  have v:=dimension dn mn dim z
  exact H n p P d m _ data skew close dn mn le_rfl v.1 v.2

end SelfNormalized.WildCube.Information
end
end

/-! ## Explicit dependence on dimension -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open EmpiricalCube Replica
variable {M β b ρ d m:ℝ} {P Q:RowLaw p} {A:Mat p}

theorem split_cost [NeZero n] [NeZero p]
    (grow:4*log n≤slope B/2*log p)
    (small:d+m+2≤(p:ℝ)^(slope B/2)) : admissible B d m n p := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have np1:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have eq: (n:ℝ)^4 ≤ (p:ℝ)^(slope B/2):=by
    rw [Real.rpow_def_of_pos pp,←exp_log np,←exp_nat_mul]
    apply exp_le_exp.mpr
    norm_num
    linarith only [grow]
  unfold admissible
  calc
    _ ≤ (n:ℝ)^4*(d+m+2):=by
      linarith only [mul_le_mul_of_nonneg_left np1 (show 0≤(n:ℝ)^3 by positivity)]
    _ ≤ (p:ℝ)^(slope B/2)*(p:ℝ)^(slope B/2):=by
      apply (mul_le_mul_of_nonneg_left small (show 0≤(n:ℝ)^4 by positivity)).trans
      exact mul_le_mul_of_nonneg_right eq (by positivity)
    _ = _:=by rw [←Real.rpow_add pp,add_halves]

theorem exponential_dimension (h:Parameters ν B η β M κ K b ρ) (z:Bool) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ γ:ℝ,0<γ → ∀ᶠ n:ℕ in atTop,
      let p:=gaussianDimension γ n
      letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
      ∀ (P:RowLaw p) (d m:ℝ),
      Data S M κ K b ρ n P → (z=true → RetainedJoin.third P) →
      Near P d m → 0≤d → 0≤m → d+m+2≤(p:ℝ)^(slope B/2) →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*rate z n p := by
  obtain ⟨C,S,cp,sp,H⟩:=high_dimension h z
  refine ⟨C,S,cp,sp,?_⟩
  intro γ gp
  have a:=half_pos (slope_pos B)
  filter_upwards [large_log gp (4/(slope B/2)),eventually_ge_atTop 1] with n g hn
  let p:=gaussianDimension γ n
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ a,mul_comm _ (slope B/2)] at g
  intro _ P d m data skew close dn mn small
  exact H n p P d m data skew close dn mn (split_cost g small)

def envelope (z:Bool) (B d m:ℝ) (n p:ℕ) :=
  max (rate z n p) (max ((budget B d n p)^((1:ℝ)/3)) (sqrt (editBudget B m n p)))

theorem all_dimensions (h:Parameters ν B η β M κ K b ρ) (z:Bool) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:RowLaw p) (d m:ℝ),
      Data S M κ K b ρ n P → (z=true → RetainedJoin.third P) →
      Near P d m → 0≤d → 0≤m →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*envelope z B d m n p := by
  obtain ⟨C,S,cp,sp,H⟩:=near_coverage h z
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P d m data skew close dn mn
  apply H n p P d m _ data skew close dn mn (le_max_left ..)
  · have w:0≤budget B d n p:=by unfold budget;positivity
    have eq:(budget B d n p^((1:ℝ)/3))^3=budget B d n p:=by
      rw [←Real.rpow_mul_natCast w,show (1:ℝ)/3*((3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
    exact eq.ge.trans (pow_le_pow_left₀ (by positivity)
      ((le_max_left ..).trans (le_max_right ..)) 3)
  · have w:0≤editBudget B m n p:=by unfold editBudget;positivity
    exact (sq_sqrt w).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _)
      ((le_max_right ..).trans (le_max_right ..)) 2)

end SelfNormalized.WildCube.Information
end
end

/-! ## A scalar tail price for the observed statistic -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves (scalarTailPrice canonicalConstant partialSN joint_witness_exceedance residualTail_eq squared_self_normalized_tail)
open EmpiricalCube Replica
variable {M m u:ℝ} {P Q:RowLaw p} {A:Mat p}

def capSize (M:ℝ):=1+256*(4*(1+M))^2+(512*canonicalConstant*(1+M))^2
def tailCost : ℝ := 4+16*(1+exp 1)*exp (1/2)
theorem tailCost_pos:0<tailCost:=by unfold tailCost;positivity

theorem tail_cost [NeZero n] (mp:0≤M) (up:1≤u)
    (small:capSize M*u^2 ≤ n) :
    scalarTailPrice M n u ≤ tailCost*exp (-(u^2/4)) := by
  let a:=256*(4*(1+M))^2
  let b:=512*canonicalConstant*(1+M)
  have cp:0<canonicalConstant:=by unfold canonicalConstant;positivity
  have bp:0<b:=by unfold b;positivity
  have ap:0<a:=by unfold a;positivity
  change (1+a+b^2)*u^2 ≤ (n:ℝ) at small
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have un:0<u:=by linarith
  have lo:-(n:ℝ)/a≤-(u^2/4) := by
    rw [div_le_iff₀ ap]
    linarith only [small,sq_nonneg u,mul_nonneg (sq_nonneg b) (sq_nonneg u),
      mul_nonneg ap.le (sq_nonneg u)]
  have sc:b*u≤sqrt n:=by
    apply le_sqrt_of_sq_le
    rw [mul_pow]
    linarith only [small,mul_nonneg ap.le (sq_nonneg u),sq_nonneg u]
  have term:8*canonicalConstant*(1+M)*(u+1)^3/sqrt n≤u^2/8:=by
    rw [div_le_iff₀ (sqrt_pos.mpr np)]
    apply le_trans _ (mul_le_mul_of_nonneg_left sc (by positivity))
    have ub:=pow_le_pow_left₀ (by positivity : 0≤u+1) (by linarith: u+1≤2*u) 3
    unfold b
    linarith only [mul_le_mul_of_nonneg_left ub
      (show 0≤canonicalConstant*(1+M) by positivity)]
  let v:=8*canonicalConstant*(1+M)*(u+1)^3/sqrt n+(1-u^2)/2
  have px:u+1≤4*exp (u^2/8):=by linarith [add_one_le_exp (u^2/8),sq_nonneg (u-1)]
  have w:(u+1)*exp v≤4*exp (1/2)*exp (-(u^2/4)):=by
    apply (mul_le_mul_of_nonneg_right px (exp_pos v).le).trans
    rw [mul_assoc,mul_assoc,←exp_add,←exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    unfold v;linarith only [term]
  unfold tailCost
  change 2*(2*exp (-(n:ℝ)/a)+2*(1+exp 1)*(u+1)*exp v)≤_
  linarith only [exp_le_exp.mpr lo,mul_le_mul_of_nonneg_left w
    (by positivity:0≤1+exp 1)]

theorem slope_small (B:ℝ) : slope B ≤ 1/8:=by
  unfold Concentration.slope
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg B,sq_nonneg (B^2)]

end SelfNormalized.WildCube.Information
end
end

/-! ## Marking altered coordinates -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves (scalarTailPrice canonicalConstant partialSN joint_witness_exceedance residualTail_eq squared_self_normalized_tail)
open EmpiricalCube Replica
variable {M m u:ℝ} {P Q:RowLaw p} {A:Mat p}
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ProbabilityMeasure Ω)
  {X Y:Ω→Vec p}

def mismatch (X Y:Ω→Vec p) (j:Fin p) (w:Ω) : ℝ :=
  if X w j=Y w j then 0 else 1

theorem mis_m (xm:Measurable X) (ym:Measurable Y) (j:Fin p):
    Measurable (mismatch X Y j) := Measurable.ite (measurableSet_eq_fun
      ((measurable_pi_apply j).comp xm) ((measurable_pi_apply j).comp ym))
    measurable_const measurable_const
omit [MeasurableSpace Ω] in
theorem mis_mem (X Y:Ω→Vec p) (j:Fin p) (x:Ω):mismatch X Y j x∈Icc (0:ℝ) 1 := by
  unfold mismatch;split <;>simp

def active (X Y:Ω→Vec p) (i:Fin n) (j:Fin p) (u:ℝ) :=
  {z:Fin n→Ω | X (z i) j≠Y (z i) j ∧
    u^2+1≤(partialSN Finset.univ (fun k=>X (z k) j))^2}

theorem fourth_coordinate (xlaw:MeasurePreserving X (μ:Measure Ω) (P:Measure (Vec p)))
    (std:standardRows P) (mom:momentBound P 4 M)
    (j:Fin p) (k:ℕ) [NeZero k] (up:0≤u) :
    (OrdinaryWildThreeHalves.sample μ k).real
      {z|u^2≤(partialSN Finset.univ (fun i=>X (z i) j))^2} ≤ scalarTailPrice M k u := by
  have r2: (∫x:Vec p,(x j)^2 ∂(P:Measure (Vec p)))=1:=by
    simp only [sq];exact (std j).2
  have i2:Integrable (fun x=>x j^2) (P:Measure (Vec p)):=by
    by_contra bad
    exact zero_ne_one ((integral_undef bad).symm.trans r2)
  have e(x:Vec p): |x j|^(4:ℝ)=x j^4:=by
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Even.pow_abs (by decide:Even 4)]
  have mm:=mom j
  simp_rw [e] at mm
  have eq {f:Vec p→ℝ} (mf:Measurable f) :
      (∫w,f (X w) ∂(μ:Measure Ω))=(∫x,f x ∂(P:Measure (Vec p))):=by
    rw [←integral_map xlaw.measurable.aemeasurable mf.aestronglyMeasurable,xlaw.map_eq]
  have m2 : Measurable (fun x:Vec p=>x j^2):=by fun_prop
  have m4 : Measurable (fun x:Vec p=>x j^4):=by fun_prop
  exact squared_self_normalized_tail μ k (fun w=>X w j) ((measurable_pi_apply j).comp xlaw.measurable)
    ((xlaw.integrable_comp m4.aestronglyMeasurable).mpr mm.1)
    ((xlaw.integrable_comp m2.aestronglyMeasurable).mpr i2)
    ((eq (measurable_pi_apply j)).trans (std j).1) ((eq m2).trans r2)
    ((eq m4).trans_le mm.2) up

theorem active_bound (xlaw:MeasurePreserving X (μ:Measure Ω) (P:Measure (Vec p)))
    (ym:Measurable Y) (std:standardRows P) (mom:momentBound P 4 M)
    (i:Fin n) (j:Fin p) (hn:2≤n) (up:0≤u) :
    (OrdinaryWildThreeHalves.sample μ n).real (active X Y i j u) ≤
      (∫w,mismatch X Y j w ∂(μ:Measure Ω))*scalarTailPrice M (n-1) u := by
  have xm:=xlaw.measurable
  let F:=mismatch X Y j
  have q:=joint_witness_exceedance μ (fun w=>X w j) ((measurable_pi_apply j).comp xm)
    {i} (fun _=>F) (u^2+1) (C:=1) (fun _=>mis_m xm ym j)
    (fun _ x=>(mis_mem X Y j x).1) (fun _ x=>(mis_mem X Y j x).2)
  simp only [Finset.prod_singleton,Finset.card_singleton,Nat.cast_one,add_sub_cancel_right] at q
  rw [residualTail_eq] at q
  have me:MeasurableSet (active X Y i j u):=by
    apply MeasurableSet.inter
    · exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    · change MeasurableSet {z:Fin n→Ω|u^2+1≤(partialSN Finset.univ (fun k=>X (z k) j))^2}
      apply measurableSet_le measurable_const;unfold partialSN;fun_prop
  have id (z:Fin n→Ω):
      F (z i)*(if u^2+1≤(partialSN Finset.univ (fun k=>X (z k) j))^2 then 1 else 0) =
        (active X Y i j u).indicator (fun _=>1) z := by
    by_cases e:X (z i) j=Y (z i) j
    · simp [F,mismatch,indicator,active,e]
    simp [F,mismatch,indicator,active,e]
  simp_rw [id] at q
  rw [integral_indicator me,setIntegral_const,smul_eq_mul,mul_one] at q
  haveI:NeZero (n-1):=⟨by omega⟩
  exact q.trans (mul_le_mul_of_nonneg_left (fourth_coordinate μ xlaw std mom j (n-1) up)
    (integral_nonneg (fun x=>(mis_mem X Y j x).1)))

end SelfNormalized.WildCube.Information
end
end

/-! ## Deleting the row with a marked coordinate -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves (scalarTailPrice canonicalConstant partialSN joint_witness_exceedance residualTail_eq squared_self_normalized_tail)
open EmpiricalCube Replica
variable {M m u:ℝ} {P Q:RowLaw p} {A:Mat p}
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ProbabilityMeasure Ω)
  {X Y:Ω→Vec p}

theorem changed_winners (xlaw:MeasurePreserving X (μ:Measure Ω) (P:Measure (Vec p)))
    (ym:Measurable Y) (std:standardRows P) (mom:momentBound P 4 M)
    (hn:2≤n) (up:0≤u) :
    (OrdinaryWildThreeHalves.sample μ n).real (⋃i:Fin n,⋃j:Fin p,active X Y i j u) ≤
      (n:ℝ)*(∫w,changes (X w) (Y w) ∂(μ:Measure Ω))*scalarTailPrice M (n-1) u := by
  have b (i:Fin n) : (OrdinaryWildThreeHalves.sample μ n).real (⋃j:Fin p,active X Y i j u) ≤
      (∫w,changes (X w) (Y w) ∂(μ:Measure Ω))*scalarTailPrice M (n-1) u := by
    apply (measureReal_iUnion_fintype_le _).trans
    apply (Finset.sum_le_sum (s:=Finset.univ)
      (fun j _=>active_bound μ xlaw ym std mom i j hn up)).trans_eq
    rw [←Finset.sum_mul]
    have fi (j:Fin p):Integrable (mismatch X Y j) (μ:Measure Ω):=
      good_int _ (mis_m xlaw.measurable ym j) (mis_mem X Y j)
    rw [←integral_finset_sum _ (fun j _=>fi j)]
    rfl
  apply (measureReal_iUnion_fintype_le _).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>b i)).trans_eq
  simp [mul_assoc]

theorem box_compare (xlaw:MeasurePreserving X (μ:Measure Ω) (P:Measure (Vec p)))
    (ylaw:MeasurePreserving Y (μ:Measure Ω) (Q:Measure (Vec p)))
    (std:standardRows P) (mom:momentBound P 4 M)
    (hn:2≤n) (up:0≤u) (tp:0≤t) (below:u^2+1≤t^2) :
    rectangleMass Q n (cube t) ≤ rectangleMass P n (cube t)+
      (n:ℝ)*(∫w,changes (X w) (Y w) ∂(μ:Measure Ω))*scalarTailPrice M (n-1) u := by
  let ξ:=OrdinaryWildThreeHalves.sample μ n
  let ok:=fun U:Ω→Vec p=>{z:Fin n→Ω | ∀j,|component (fun i=>U (z i)) j|≤t}
  have box (R:RowLaw p) (U:Ω→Vec p) (law:MeasurePreserving U (μ:Measure Ω)
      (R:Measure (Vec p))) : rectangleMass R n (cube t)=ξ.real (ok U):=by
    have l:MeasurePreserving (fun z:Fin n→Ω=>fun i=>U (z i)) ξ (sample R n):=
      measurePreserving_pi _ _ (fun _=>law)
    have me:MeasurableSet {x:Rows n p|∀j,|component x j|≤t}:=by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun j=>measurableSet_le
        (by unfold component columnNorm;fun_prop) measurable_const
    exact (congrArg ENNReal.toReal (l.measure_preimage me.nullMeasurableSet)).symm
  have sub:ok Y ⊆ ok X ∪ (⋃i:Fin n,⋃j:Fin p,active X Y i j u):=by
    intro z hz
    by_cases b:z∈ok X
    · exact Or.inl b
    right
    change ¬∀j,|component (fun i=>X (z i)) j|≤t at b
    push_neg at b
    obtain ⟨j,b⟩:=b
    have ex:∃i,X (z i) j≠Y (z i) j:=by
      by_contra! neg
      have eq:component (fun i=>X (z i)) j=component (fun i=>Y (z i)) j:=by
        simp only [component,columnNorm,neg]
      rw [eq] at b
      exact (not_le.mpr b) (hz j)
    obtain ⟨i,hi⟩:=ex
    have bd:=below.trans (pow_le_pow_left₀ tp b.le 2)
    rw [sq_abs] at bd
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hi,bd⟩⟩
  rw [box Q Y ylaw,box P X xlaw]
  exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl
    (changed_winners μ xlaw ylaw.measurable std mom hn up)))

end SelfNormalized.WildCube.Information
end
end

/-! ## Comparison of the two observed maxima -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves (scalarTailPrice canonicalConstant partialSN joint_witness_exceedance residualTail_eq squared_self_normalized_tail)
open EmpiricalCube Replica
variable {M m u:ℝ} {P Q:RowLaw p} {A:Mat p}

theorem same_cost (x y:Vec p): changes y x=changes x y:=by
  unfold changes;apply Finset.sum_congr rfl;intro i _;simp [eq_comm]

theorem box_difference (std:standardRows P) (mom:momentBound P 4 M)
    (stq:standardRows Q) (moq:momentBound Q 4 M) (pair:Coupled P Q m)
    (hn:2≤n) (up:0≤u) (tp:0≤t) (below:u^2+1≤t^2) :
    |rectangleMass P n (cube t)-rectangleMass Q n (cube t)| ≤
      (n:ℝ)*m*scalarTailPrice M (n-1) u := by
  obtain ⟨μ,mi,fst,snd,cm⟩:=pair
  let μ':ProbabilityMeasure (Vec p × Vec p):=⟨μ,mi⟩
  have x:=box_compare μ' fst snd std mom hn up tp below
  have y:=box_compare μ' snd fst stq moq hn up tp below
  simp_rw [show (fun w:Vec p × Vec p=>changes w.2 w.1)=(fun w=>changes w.1 w.2)
    from funext (fun _=>same_cost ..)] at y
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cm (Nat.cast_nonneg n)) (by unfold scalarTailPrice;positivity))
  change |_-_|≤(n:ℝ)*(∫w,changes w.1 w.2 ∂(μ':Measure (Vec p × Vec p)))*_
  exact abs_le.mpr ⟨by linarith only [x],by linarith only [y]⟩

def cutoffLog (K η:ℝ):=2*(1+|log (Concentration.envelope K η)|)

theorem tail_threshold [NeZero p] (hn:2≤n) (mp:0≤M)
    (big:cutoffLog K η ≤ log p) (size:capSize M*log p≤n)
    (bound:log p≤log (Concentration.envelope K η)+t^2) (B:ℝ) :
    ∃u:ℝ,0≤u ∧ u^2+1≤t^2 ∧ scalarTailPrice M (n-1) u ≤ tailCost*(decay B p)^2 := by
  let u:=sqrt (log p/2)
  unfold cutoffLog at big
  have l:1≤log p/2:=by linarith [abs_nonneg (log (Concentration.envelope K η))]
  have q:u^2=log p/2:=sq_sqrt (zero_le_one.trans l)
  have up:1≤u:=Real.one_le_sqrt.mpr l
  have below:u^2+1≤t^2:=by linarith [le_abs_self (log (Concentration.envelope K η))]
  have zn:1≤(n:ℝ)/2:=by
    have a:(2:ℝ)≤n:=by exact_mod_cast hn
    linarith
  have si:capSize M*u^2 ≤ ((n-1:ℕ):ℝ):=by
    rw [q,Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
    linarith
  haveI:NeZero (n-1):=⟨by omega⟩
  refine ⟨u,zero_le_one.trans up,below,(tail_cost mp up si).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ tailCost_pos.le
  rw [decay,exponent,sq (exp _),←exp_add]
  apply exp_le_exp.mpr
  linarith only [q,mul_le_mul_of_nonneg_right (slope_small B) (by linarith:0≤log p)]

end SelfNormalized.WildCube.Information
end
end

/-! ## A uniform estimate at central radii -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves (scalarTailPrice canonicalConstant partialSN joint_witness_exceedance residualTail_eq squared_self_normalized_tail)
open EmpiricalCube Replica
variable {M m u:ℝ} {P Q:RowLaw p} {A:Mat p}

variable {e:ℝ}

def obsCost (M K η:ℝ) := 2+exp (cutoffLog K η)+capSize M+tailCost

theorem size_floor (n p:ℕ) [NeZero n] [NeZero p] :
    log p ≤ (n:ℝ)*target n p := by
  have lp:=log_nonneg (show 1≤(p:ℝ) by exact_mod_cast NeZero.pos p)
  have ln:=log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  rw [target,mul_comm,div_mul_cancel₀ _ np.ne']
  apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _)
    (one_le_pow₀ (show 1≤1+log n by linarith)))
  unfold ell;nlinarith

theorem obs_pos (M K η:ℝ):0<obsCost M K η:=by
  have :=tailCost_pos
  unfold obsCost capSize
  positivity

theorem comparison_boxes [NeZero n] [NeZero p]
    (std:standardRows P) (mom:momentBound P 4 M)
    (stq:standardRows Q) (moq:momentBound Q 4 M) (pair:Coupled P Q m)
    (mp:0≤M) (mn:0≤m) (tp:0≤t)
    (bound:log p≤log (Concentration.envelope K η)+t^2)
    (low:target n p≤e) (dim:budget B 0 n p≤e^3) (few:editBudget B m n p≤e^2) :
    |rectangleMass P n (cube t)-rectangleMass Q n (cube t)| ≤ obsCost M K η*e := by
  let C:=obsCost M K η
  have ep:=(target_pos n p).trans_le low
  have ct:0<capSize M:=by unfold capSize;positivity
  have b:C≥2+exp (cutoffLog K η)+capSize M+tailCost:=le_rfl
  have cp:=tailCost_pos
  have ex:=exp_pos (cutoffLog K η)
  by_cases large:1≤C*e
  · letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
    letI:IsProbabilityMeasure (sample Q n):=Measure.pi.instIsProbabilityMeasure _
    have a:rectangleMass P n (cube t)∈Icc (0:ℝ) 1:=⟨measureReal_nonneg,measureReal_le_one⟩
    have d:rectangleMass Q n (cube t)∈Icc (0:ℝ) 1:=⟨measureReal_nonneg,measureReal_le_one⟩
    exact le_trans (abs_le.mpr ⟨by linarith [a.1,d.2],by linarith [d.1,a.2]⟩) large
  have ce (x:ℝ) (xc:x≤C):x*e≤1:=(mul_le_mul_of_nonneg_right xc ep.le).trans (le_of_not_ge large)
  have eu:e≤1:=by simpa using ce 1 (by linarith)
  have hn:2≤n:=by
    have k:1/(n:ℝ)≤e:=((q_floor n p).trans (q_budget n p)).trans low
    by_contra h
    have eq:n=1:=by have := NeZero.pos n;omega
    norm_num [eq] at k
    linarith [ce 2 (by linarith)]
  have size:capSize M*log p≤n:=by
    have q:=ce (capSize M) (by linarith)
    have a:log p≤(n:ℝ)*e:=(size_floor n p).trans (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left a ct.le,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg n)]
  have big:cutoffLog K η ≤ log p:=by
    have q:=ce (exp (cutoffLog K η)) (by linarith)
    have d:(decay B p)^2≤e:=by
      unfold budget at dim
      linarith only [dim,sq_nonneg (decay B p),
        pow_le_of_le_one ep.le eu (by decide:(3:ℕ)≠0)]
    have pl:0≤log p:=log_nonneg (by exact_mod_cast NeZero.pos p)
    have z:=mul_le_mul_of_nonneg_left d ex.le
    apply le_trans _ (show slope B*log p≤log p by
      linarith only [mul_le_mul_of_nonneg_right (slope_small B) pl,pl])
    have r:=z.trans q
    rw [decay,exponent,sq (exp _),←exp_add,←exp_add,exp_le_one_iff] at r
    linarith
  obtain ⟨u,up,below,ub⟩:=tail_threshold hn mp big size bound B
  apply (box_difference std mom stq moq pair hn up tp below).trans
  apply (mul_le_mul_of_nonneg_left ub (by positivity : 0≤(n:ℝ)*m)).trans
  have cm:tailCost≤C:=by linarith
  rw [←mul_assoc,mul_comm _ tailCost,mul_assoc]
  exact mul_le_mul cm (few.trans (by nlinarith)) (by positivity) (cp.le.trans cm)

end SelfNormalized.WildCube.Information
end
end

/-! ## Coverage with a coupled Gaussian reference -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves (scalarTailPrice canonicalConstant partialSN joint_witness_exceedance residualTail_eq squared_self_normalized_tail)
open EmpiricalCube Replica
variable {M m u:ℝ} {P Q:RowLaw p} {A:Mat p}

/-- A coupling to a standardized Gaussian law. The two laws may have different
correlations and the observed law may be singular. -/
def Sparse (P:RowLaw p) (κ K m:ℝ) : Prop :=
  ∃ (Q:RowLaw p) (A:Mat p), Representation Q A ∧ standardRows Q ∧
    spectralBounds Q κ K ∧ Coupled P Q m

theorem sparse_coverage (wt:matching ν B) (hp:0<η) (hu:η<1/2)
    (kp:0<κ) (ku:κ≤K) (mp:3≤M) :
    ∃ C:ℝ,0<C ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:RowLaw p) (m e:ℝ),
      standardRows P → momentBound P 4 M → Sparse P κ K m →
      0≤m → target n p ≤ e → budget B 0 n p≤e^3 → editBudget B m n p≤e^2 →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*e := by
  have half:=half_pos hp
  obtain ⟨C,S,cp,_,pop⟩:=population (gaussian_parameters wt hp hu kp ku) true
  obtain ⟨J,T,jp,_,bias⟩:=q_gaussian_bias (gaussian_parameters wt half (by linarith) kp ku)
  let L:=factor κ K B (η/2)+scaleFactor K B (η/2)
  have lp:0<L:=add_pos (factor_pos ..) (by unfold scaleFactor;positivity)
  let C' := obsCost M K (η/2)+C
  have cp':0<C':=add_pos (obs_pos ..) cp
  refine ⟨(C'+(J+1)+2*L+2*(J+1)/η)*2,by positivity,?_⟩
  intro n p _ _ P m e std mom sparse mn low dim few
  obtain ⟨Q,A,rep,qs,sp,pair⟩:=sparse
  have data:=gaussian_data rep qs sp kp S n
  have moq:momentBound Q 4 M:=fun i=>⟨(data.fourth i).1,(data.fourth i).2.trans mp⟩
  have ep:=(target_pos n p).trans_le low
  have ee:e≤2*e:=by linarith
  rw [mul_assoc]
  apply comparison P Q Q A hp hu cp' jp lp (show 0<2*e by positivity) qs rep.gram
  · intro t ct
    have bound:=lower_threshold data rep.gram (kp.trans_le ku) half ct
    have d:=comparison_boxes std mom qs moq pair (by linarith:0≤M) mn (radius_nonneg half ct) bound low dim few
    have z:|rectangleMass Q n (cube t)-curve A t|≤C*target n p:=
      pop n p Q A data rep.gram (fun _=>reflected_third (gaussian_reflected rep)) t
    apply (abs_sub_le _ (rectangleMass Q n (cube t)) _).trans
    unfold C';rw [add_mul]
    exact add_le_add (d.trans (mul_le_mul_of_nonneg_left ee (obs_pos ..).le))
      (z.trans (mul_le_mul_of_nonneg_left (low.trans ee) cp.le))
  · intro t ct
    exact (bias n p Q A (gaussian_data rep qs sp kp T n) rep t ct).trans
      (mul_le_mul_of_nonneg_left (low.trans ee) jp.le)
  · intro t ct eu
    exact near_crossing wt kp ku half data rep.gram pair rep (entropy_self _) le_rfl mn ep eu dim few ct

end SelfNormalized.WildCube.Information
end
end

/-! ## Sparse changes in high dimensions -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves (scalarTailPrice canonicalConstant partialSN joint_witness_exceedance residualTail_eq squared_self_normalized_tail)
open EmpiricalCube Replica
variable {M m u:ℝ} {P Q:RowLaw p} {A:Mat p}

/-- A high-dimensional bound for arbitrary skewness on the edited coordinates.
Neither a characteristic function gap nor spectral bounds are imposed on P. -/
theorem sparse_high (wt:matching ν B) (hp:0<η) (hu:η<1/2)
    (kp:0<κ) (ku:κ≤K) (mp:3≤M) :
    ∃ C:ℝ,0<C ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:RowLaw p) (m:ℝ),
      standardRows P → momentBound P 4 M → Sparse P κ K m →
      0≤m → (n:ℝ)^3*(m+2)≤(p:ℝ)^slope B →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*target n p := by
  obtain ⟨C,cp,H⟩:=sparse_coverage wt hp hu kp ku mp
  refine ⟨C,cp,?_⟩
  intro n p _ _ P m std mom close mn size
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have floor:1/(n:ℝ)≤target n p:=(q_floor n p).trans (q_budget n p)
  have id:(decay B p)^2 = ((p:ℝ)^(slope B))⁻¹:=by
    rw [decay,exponent,sq,←exp_add,rpow_def_of_pos pp,←exp_neg]
    congr 1;ring
  apply H n p P m _ std mom close mn le_rfl
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) floor 3)
    rw [budget, mul_zero,zero_add,id,←div_eq_mul_inv,div_pow,one_pow,
      div_le_div_iff₀ (by positivity) (pow_pos np _),one_mul]
    linarith only [size, mul_nonneg (pow_nonneg np.le 3) mn]
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) floor 2)
    rw [editBudget,id,←div_eq_mul_inv,div_pow,one_pow,
      div_le_div_iff₀ (by positivity) (pow_pos np _),one_mul]
    linarith only [size, pow_pos np 3]

theorem sparse_exponential (wt:matching ν B) (hp:0<η) (hu:η<1/2)
    (kp:0<κ) (ku:κ≤K) (mp:3≤M) :
    ∃ C:ℝ,0<C ∧ ∀ γ:ℝ,0<γ → ∀ᶠ n:ℕ in atTop,
      let p:=gaussianDimension γ n
      letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
      ∀ (P:RowLaw p) (m:ℝ), standardRows P → momentBound P 4 M →
      Sparse P κ K m → 0≤m → m+2≤(p:ℝ)^(slope B/2) →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*target n p := by
  obtain ⟨C,cp,H⟩:=sparse_high wt hp hu kp ku mp
  refine ⟨C,cp,?_⟩
  intro γ gp
  have a:=half_pos (slope_pos B)
  filter_upwards [large_log gp (4/(slope B/2)),eventually_ge_atTop 1] with n g hn
  let p:=gaussianDimension γ n
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ a,mul_comm _ (slope B/2)] at g
  intro _ P m std mom close mn small
  apply H n p P m std mom close mn
  have dim:=split_cost (p:=p) (d:=0) (m:=m) g (by simpa using small)
  unfold admissible at dim
  apply le_trans _ dim
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [zero_add]
  linarith only [le_mul_of_one_le_left mn (show 1≤(n:ℝ) by exact_mod_cast hn)]

end SelfNormalized.WildCube.Information
end
end

/-! ## Changing the law of a conditional probability -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves (scalarTailPrice canonicalConstant partialSN joint_witness_exceedance residualTail_eq squared_self_normalized_tail)
open EmpiricalCube Replica
variable {M m u:ℝ} {P Q:RowLaw p} {A:Mat p}

theorem mean_shift [NeZero p] (P Q:RowLaw p) (ν:ProbabilityMeasure ℝ)
    (n:ℕ) (t:ℝ) {e:ℝ} (en:0≤e) :
    |meanCDF ν n P t-meanCDF ν n Q t|≤e+(sample P n).real (away ν n Q t e) := by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure (sample Q n):=Measure.pi.instIsProbabilityMeasure _
  let a:=meanCDF ν n Q t
  have ra : a ∈ Icc (0:ℝ) 1:=by
    refine ⟨integral_nonneg fun x => (wildCDF_mem ν t x).1,?_⟩
    apply (integral_mono (good_int (sample Q n) (wildCDF_measurable ν t) (wildCDF_mem ν t))
      (integrable_const (1:ℝ)) (fun x => (wildCDF_mem ν t x).2)).trans_eq
    rw [integral_const,measureReal_univ_eq_one,one_smul]
  let E:=away ν n Q t e
  have me:MeasurableSet E:=measurableSet_le measurable_const ((wildCDF_measurable ν t).sub_const a).abs
  have fi:=good_int μ (wildCDF_measurable ν t) (wildCDF_mem ν t)
  have gi:Integrable (E.indicator (fun _=> (1:ℝ))) μ:=(integrable_const _).indicator me
  have d:meanCDF ν n P t-a=∫x,wildCDF ν t x-a ∂μ:=by
    rw [integral_sub fi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
    rfl
  change |meanCDF ν n P t-a|≤e+μ.real E
  rw [d,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (fi.sub (integrable_const a)).norm
    ((integrable_const e).add gi) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const e) gi,integral_const,measureReal_univ_eq_one,
      one_smul,integral_indicator me,setIntegral_const,smul_eq_mul,mul_one]
  · intro x
    change ‖wildCDF ν t x - a‖≤e+E.indicator (fun _=> (1:ℝ)) x
    rw [Real.norm_eq_abs]
    by_cases hx:x∈E
    · rw [indicator_of_mem hx]
      have w:=wildCDF_mem ν t x
      exact abs_le.mpr ⟨by linarith [ra.1,ra.2,w.1,w.2],by linarith [ra.1,ra.2,w.1,w.2]⟩
    rw [indicator_of_not_mem hx,add_zero]
    exact le_of_not_ge hx

end SelfNormalized.WildCube.Information
end
end

/-! ## Joint third moments of the two replicas -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open EmpiricalCube Replica
variable {M β b ρ d m:ℝ} {P R Q:RowLaw p} {A:Mat p}

theorem choose_replica (i:Fin (p+p)) :
    ∃ (j:Fin p) (f:ℝ × ℝ → ℝ), ∀z:Vec p × (ℝ × ℝ), Replica.join z i=z.1 j*f z.2 := by
  induction i using Fin.addCases with
  | left i => exact ⟨i,Prod.fst,fun z=>by simp only [Replica.join,Fin.append_left,Fin.append_right]⟩
  | right i => exact ⟨i,Prod.snd,fun z=>by simp only [Replica.join,Fin.append_left,Fin.append_right]⟩

theorem pair_third (h:RetainedJoin.third P) (ν:ProbabilityMeasure ℝ) :
    RetainedJoin.third (pairLaw P ν) := by
  intro i j k
  obtain ⟨a,f,hf⟩:=choose_replica i
  obtain ⟨b,g,hg⟩:=choose_replica j
  obtain ⟨c,r,hr⟩:=choose_replica k
  have eq (z : Vec p × (ℝ × ℝ)) :
      Replica.join z i * Replica.join z j * Replica.join z k =
      (z.1 a*z.1 b*z.1 c)*(f z.2*g z.2*r z.2) := by rw [hf,hg,hr]; ring
  change (∫ y, y i*y j*y k ∂(pairBase P ν).map Replica.join) = 0
  rw [integral_map join_meas.aemeasurable
    ((show Measurable (fun y : Vec (p+p) => y i*y j*y k) by fun_prop).aestronglyMeasurable)]
  simp_rw [eq]
  rw [show pairBase P ν=(P : Measure (Vec p)).prod (BiWeight ν) from rfl,
    integral_prod_mul (μ:=(P : Measure (Vec p))) (ν:=BiWeight ν)
      (fun x => x a*x b*x c) (fun w => f w*g w*r w), h a b c,zero_mul]

theorem zero_pair_rate (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → RetainedJoin.third P →
    PairEstimate ν P n A (C * target n p) := by
  obtain ⟨d,dp,du,drv⟩ := damping_exists h.weights.1
  have d0 : 0 ≤ 1-d*(1-ρ) := by
    linarith only [mul_le_mul_of_nonneg_right du (sub_nonneg.mpr h.gap_hi.le),h.gap_lo]
  have d1 : 1-d*(1-ρ) < 1 := sub_lt_self _ (mul_pos dp (sub_pos.mpr h.gap_hi))
  obtain ⟨C,S,cp,sp,pop⟩ := zero_rate (mul_nonneg h.moment (show 0 ≤ B^4 by positivity))
    h.lower (h.lower.trans_le h.ordered) (mul_pos (show (0:ℝ)<2 by norm_num) h.freq_pos) d0 d1
  refine ⟨C*4,S,by positivity,sp,?_⟩
  intro n p _ _ P A data fac sym E T e t
  letI : NeZero (p+p) := ⟨by have := NeZero.pos p; omega⟩
  have joint : Data S (M*B^4) κ K (2*b) (1-d*(1-ρ)) n (pairLaw P ν) :=
    ⟨pair_standard data.std h.weights,pair_fourth data.fourth h.weights h.moment,
      pair_spectrum data.spectrum h.weights,pair_gap dp drv h.freq_pos data.gap⟩
  have res := pop n (p+p) (pairLaw P ν) (twin A) joint (twin_factor h.weights fac)
    (pair_third sym ν) _ (tensor_test e t).rect
  rw [← G_eq _ (tensor_test e t),G_tensor A e t] at res
  rw [(raw_product n P ν e t).2]
  exact res.trans ((mul_le_mul_of_nonneg_left twice_target cp.le).trans_eq (mul_assoc _ _ _).symm)

/-- Simultaneous unconditional mean and squared-error estimates for the
auxiliary raw CDF for zero joint third moments. -/
theorem zero_before_centering (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → RetainedJoin.third P → ∀ t : ℝ,
      |(∫ x, rawCDF ν t x ∂sample P n) - curve A t| ≤ C*target n p ∧
      (∫ x, (rawCDF ν t x-curve A t)^2 ∂sample P n) ≤ 3*(C*target n p) := by
  obtain ⟨C,S,cp,sp,H⟩ := zero_pair_rate h
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A data fac sym t
  have e := H n p P A data fac sym
  rw [curve_law]
  exact ⟨e.mean (cube_test p t),e.square (cube_test p t)⟩

end SelfNormalized.WildCube.Information
end
end

/-! ## Signed effect of centering -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open EmpiricalCube Replica
variable {M β b ρ d m:ℝ} {P R Q:RowLaw p} {A:Mat p}

theorem raw_rate (h:Parameters ν B η β M κ K b ρ) (z:Bool) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:RowLaw p) (A:Mat p),
      Data S M κ K b ρ n P → (∀i j,(∑k,A i k*A j k)=correl P i j) →
      (z=true → RetainedJoin.third P) →
      ∀t,|rawMean ν P n t-curve A t|≤C*rate z n p := by
  cases z
  · obtain ⟨C,S,cp,sp,H⟩:=before_centering h
    exact ⟨C,S,cp,sp,fun n p _ _ P A data fac _ t=>(H n p P A data fac t).1⟩
  · obtain ⟨C,S,cp,sp,H⟩:=zero_before_centering h
    exact ⟨C,S,cp,sp,fun n p _ _ P A data fac third t=>(H n p P A data fac (third rfl) t).1⟩

/-- The centering error has its sign inside the data expectation. All
coordinates enter the two CDFs. The bound holds at every interior radius. -/
theorem signed_centering (h:Parameters ν B η β M κ K b ρ) (z:Bool) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P R Q:RowLaw p)
      (A:Mat p) (d m:ℝ),
      Data S M κ K b ρ n P → (z=true → RetainedJoin.third P) →
      Representation Q A → (∀i j,(∑k,A i k*A j k)=correl P i j) →
      Coupled P R m → entropyLE (R:Measure (Vec p)) (Q:Measure (Vec p)) d →
      0≤d → 0≤m → admissible B d m n p → ∀t,curve A t∈Icc η (1-η) →
      |meanCDF ν n P t-rawMean ν P n t|≤C*rate z n p := by
  obtain ⟨C,S,cp,sp,raw⟩:=raw_rate h z
  obtain ⟨J,T,jp,_,bias⟩:=q_gaussian_bias
    (gaussian_parameters h.weights h.eta_pos h.eta_lt h.lower h.ordered)
  let L:=factor κ K B η+scaleFactor K B η
  have lp:0<L:=add_pos (factor_pos ..) (by unfold scaleFactor;positivity)
  refine ⟨2+2*L+J+C,S,by positivity,sp,?_⟩
  intro n p _ _ P R Q A d m data skew ref fac pair kl dn mn dim t ct
  let e:=rate z n p
  have ep:0<e:=(target_pos n p).trans_le (rate_lower z n p)
  have r:|rawMean ν P n t-curve A t|≤C*e:=raw n p P A data fac skew t
  have v:|meanCDF ν n P t-curve A t|≤(2+2*L+J)*e:=by
    by_cases eu:2*e≤1
    · have costs:=dimension dn mn dim z
      have u:(sample P n).real (away ν n Q t (2*e))≤L*(2*e):=
        near_crossing h.weights h.lower h.ordered h.eta_pos data fac pair ref kl dn mn
          ep eu costs.1 costs.2 ct
      have f:=mean_shift P Q ν n t (show 0≤2*e by positivity)
      have w:|meanCDF ν n Q t-curve A t|≤J*e:=
        (bias n p Q A (gaussian_input data fac ref h.lower T) ref t ct).trans
          (mul_le_mul_of_nonneg_left (rate_lower z n p) jp.le)
      apply (abs_sub_le _ (meanCDF ν n Q t) _).trans
      linarith only [w,u,f]
    apply (mean_unit A P ν n t).trans
    linarith only [eu,mul_pos lp ep,mul_pos jp ep]
  exact (abs_sub_le _ (curve A t) _).trans (by
    rw [abs_sub_comm (curve A t),add_mul]
    exact add_le_add v r)

end SelfNormalized.WildCube.Information
end
end

/-! ## A non-Gaussian intermediate law -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open EmpiricalCube Replica
variable {M β b ρ d m:ℝ} {P R Q:RowLaw p} {A:Mat p}

/-- The law P that generates the observations need not have the spectrum,
joint moments or projected gap of R. The coupling is for one row. -/
theorem edited_coverage (h:Parameters ν B η β M κ K b ρ) (z:Bool) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P R:RowLaw p) (d m e:ℝ),
      standardRows P → momentBound P 4 M → Coupled P R m →
      Data S M κ K b ρ n R → (z=true → RetainedJoin.third R) →
      GaussianEntropy R d → 0≤d → 0≤m → rate z n p≤e →
      budget B d n p≤e^3 → editBudget B m n p≤e^2 →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*e := by
  have hp:=h.eta_pos
  have half:=half_pos hp
  obtain ⟨C,S,cp,sp,pop⟩:=population h z
  obtain ⟨J,T,jp,_,bias⟩:=q_gaussian_bias
    (gaussian_parameters h.weights half (by linarith [h.eta_lt]) h.lower h.ordered)
  let L:=factor κ K B (η/2)+scaleFactor K B (η/2)
  have lp:0<L:=add_pos (factor_pos ..) (by unfold scaleFactor;positivity)
  let C' := obsCost M K (η/2)+C
  have cp':0<C':=add_pos (obs_pos ..) cp
  refine ⟨(C'+(J+1)+2*L+2*(J+1)/η)*2,S,by positivity,sp,?_⟩
  intro n p _ _ P R d m e std mom pair data skew ent dn mn re dim few
  obtain ⟨Q,A,rep,fac,kl⟩:=ent
  have low:target n p≤e:=(rate_lower z n p).trans re
  have ep:=(target_pos n p).trans_le low
  have ee:e≤2*e:=by linarith
  have base:budget B 0 n p≤e^3:=by
    apply le_trans _ dim
    unfold budget
    exact mul_le_mul_of_nonneg_right
      (by linarith only [mul_nonneg (Nat.cast_nonneg n) dn]) (sq_nonneg _)
  rw [mul_assoc]
  apply comparison P Q R A hp h.eta_lt cp' jp lp (show 0<2*e by positivity) data.std fac
  · intro t ct
    have bound:=lower_threshold data fac (h.lower.trans_le h.ordered) half ct
    have a:=comparison_boxes std mom data.std data.fourth pair h.moment mn
      (radius_nonneg half ct) bound low base few
    apply (abs_sub_le _ (rectangleMass R n (cube t)) _).trans
    unfold C';rw [add_mul]
    exact add_le_add (a.trans (mul_le_mul_of_nonneg_left ee (obs_pos ..).le))
      ((pop n p R A data fac skew t).trans (mul_le_mul_of_nonneg_left (re.trans ee) cp.le))
  · intro t ct
    exact (bias n p Q A (gaussian_input data fac rep h.lower T) rep t ct).trans
      (mul_le_mul_of_nonneg_left (low.trans ee) jp.le)
  · intro t ct eu
    exact near_crossing h.weights h.lower h.ordered half data fac pair rep kl dn mn ep eu dim few ct

/-- Both costs are evaluated per row. -/
def sufficient (B d m:ℝ) (n p:ℕ) :=
  (n:ℝ)^3*((n:ℝ)*d+m+2)≤(p:ℝ)^(slope B)

theorem sufficient.bounds [NeZero n] [NeZero p] (dn:0≤d) (mn:0≤m)
    (size:sufficient B d m n p) (z:Bool) :
    budget B d n p≤(rate z n p)^3 ∧ editBudget B m n p≤(rate z n p)^2 := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have floor:1/(n:ℝ)≤rate z n p:=((q_floor n p).trans (q_budget n p)).trans (rate_lower z n p)
  have id:(decay B p)^2 = ((p:ℝ)^(slope B))⁻¹:=by
    rw [decay,exponent,sq,←exp_add,rpow_def_of_pos pp,←exp_neg]
    congr 1;ring
  unfold sufficient at size
  constructor
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) floor 3)
    rw [budget,id,←div_eq_mul_inv,div_pow,one_pow,
      div_le_div_iff₀ (by positivity) (pow_pos np _),one_mul]
    linarith only [size, mul_nonneg (pow_nonneg np.le 3) mn]
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) floor 2)
    rw [editBudget,id,←div_eq_mul_inv,div_pow,one_pow,
      div_le_div_iff₀ (by positivity) (pow_pos np _),one_mul]
    linarith only [size, pow_pos np 3,mul_nonneg (pow_nonneg np.le 4) dn]

theorem edited_high (h:Parameters ν B η β M κ K b ρ) (z:Bool) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P R:RowLaw p) (d m:ℝ),
      standardRows P → momentBound P 4 M → Coupled P R m →
      Data S M κ K b ρ n R → (z=true → RetainedJoin.third R) →
      GaussianEntropy R d → 0≤d → 0≤m → sufficient B d m n p →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*rate z n p := by
  obtain ⟨C,S,cp,sp,H⟩:=edited_coverage h z
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P R d m std mom pair data skew ent dn mn size
  have v:=sufficient.bounds dn mn size z
  exact H n p P R d m _ std mom pair data skew ent dn mn le_rfl v.1 v.2

end SelfNormalized.WildCube.Information
end
end

/-! ## Displacement of the two critical radii on the sharp scale -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open EmpiricalCube Replica Cone
variable {M m:ℝ} {X:RowLaw p}

theorem sparse_displacement [NeZero p] (hn : 2 ≤ n) (h : matching ν B) (ep : 0 < η)
    {a k e : ℝ} (ha : a ∈ Icc η (1-η)) (pos : 0 < e) (eu:e≤1)
    (cen : |k|+2*e ≤ η/2)
    (floor : gaussianRectangleConstant*(ell p)^2/(n:ℝ) ≤ η/4)
    (tiny : (decay B p)^2 ≤ (e/2)^3)
    (atRank : ∀ t : ℝ, observedCDF n p t = a+k-2*e ∨ observedCDF n p t = a+k+2*e →
      |(observedCDF n p t-columnMean ν n p t)-k| ≤ e)
    (mp:3≤M) (std:standardRows X) (mom:momentBound X 4 M)
    (pair:Coupled X (gaussianRows p) m) (mn:0≤m) (few:editBudget B m n p≤e^2)
    (big:cutoffLog 1 (η/4)≤log p) (size:capSize M*log p≤n) :
    |signedError ν n X a - k| ≤ (2+tailCost+6*scaleFactor 1 B (η/4))*e := by
  let H := observedCDF n p
  let L := scaleFactor 1 B (η/4)
  have lp : 0 < L := by unfold L scaleFactor; positivity
  have cl : a+k-2*e ∈ Icc (η/2) (1-η/2) :=
    ⟨by linarith [ha.1,neg_le_abs k],by linarith [ha.2,le_abs_self k]⟩
  have cu : a+k+2*e ∈ Icc (η/2) (1-η/2) :=
    ⟨by linarith [ha.1,neg_le_abs k],by linarith [ha.2,le_abs_self k]⟩
  obtain ⟨l,fl⟩ := (observed_reference (p:=p) hn ep).hits _ cl
  obtain ⟨u,fu⟩ := (observed_reference (p:=p) hn ep).hits _ cu
  have low : meanCDF ν n (gaussianRows p) l ≤ a-e := by
    rw [mean_column]
    linarith only [fl,(abs_le.mp (atRank l (Or.inl fl))).1]
  have high : a+e ≤ meanCDF ν n (gaussianRows p) u := by
    rw [mean_column]
    linarith only [fu,(abs_le.mp (atRank u (Or.inr fu))).2]
  have v (t) (c : H t ∈ Icc (η/2) (1-η/2)) :
      (sample X n).real (away ν n (gaussianRows p) t e) ≤ 3*L*e ∧
      |rectangleMass X n (cube t)-observedCDF n p t|≤tailCost*e := by
    have err : |H t - referenceCDF p t| ≤ η/4 :=
      (gaussian_all_rectangles_log_squared (by omega : 0 < n) (NeZero.pos p)
        (cube_rectangle t)).trans floor
    have b : referenceCDF p t ∈ Icc (η/4) (1-η/4) :=
      ⟨by linarith only [c.1,(abs_le.mp err).2],by linarith only [c.2,(abs_le.mp err).1]⟩
    have data:=normal_inputs n p 1
    have hp:0<η/4:=by positivity
    have bc:=b
    rw [←identity_curve] at bc
    have tp:=radius_nonneg hp bc
    constructor
    · have vr : (sample (gaussianRows p) n).real (away ν n (gaussianRows p) t (e/2)) ≤ L*(e/2) :=
        away_bound ν n (gaussianRows p) t (half_pos pos)
          ((gaussian_fluctuation h hp n p b).trans (mul_le_mul_of_nonneg_left tiny lp.le))
      have pr:=price_decay data.1 data.2 zero_lt_one hp bc (B:=B)
      have aux:price B t*((n:ℝ)*m) ≤ L*e^2 := by
        apply (mul_le_mul_of_nonneg_right pr (by positivity : 0≤(n:ℝ)*m)).trans
        exact (le_of_eq (by unfold editBudget L;ring :
          scaleFactor 1 B (η/4)*(decay B p)^2*(n*m) = L*editBudget B m n p)).trans
            (mul_le_mul_of_nonneg_left few lp.le)
      apply le_of_mul_le_mul_left _ pos
      apply (move_cross h tp pos pair n (gaussianRows p)).trans
      linarith only [aux,mul_le_mul_of_nonneg_left vr pos.le,mul_pos lp (sq_pos_of_pos pos)]
    · have bound:=lower_threshold data.1 data.2 zero_lt_one hp bc
      obtain ⟨w,wp,below,ub⟩:=tail_threshold hn (by linarith : 0≤M) big size bound B
      have d:=normal_data 1 n p
      have moq:momentBound (gaussianRows p) 4 M:=fun i=>⟨(d.fourth i).1,(d.fourth i).2.trans mp⟩
      apply (box_difference std mom d.std moq pair hn wp tp below).trans
      apply (mul_le_mul_of_nonneg_left ub (by positivity : 0≤(n:ℝ)*m)).trans
      rw [←mul_assoc,mul_comm _ tailCost,mul_assoc]
      exact mul_le_mul_of_nonneg_left (few.trans (by nlinarith)) tailCost_pos.le
  have vl := v l (by unfold H;rw [fl];exact cl)
  have vu := v u (by unfold H;rw [fu];exact cu)
  have a1 : a+k-rectangleMass X n (cube l) ≤ (2+tailCost)*e := by
    linarith only [fl,(abs_le.mp vl.2).1]
  have a2 : rectangleMass X n (cube u)-(a+k) ≤ (2+tailCost)*e := by
    linarith only [fu,(abs_le.mp vu.2).2]
  exact (external_bracket low high a1 a2 vl.1 vu.1).trans_eq (by unfold L;ring)

end SelfNormalized.WildCube.Information
end
end

/-! ## Negligible effects of sparse changes -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open EmpiricalCube Replica Cone
variable {M a ε:ℝ} {ι:Type*} {l:Filter ι} {N P:ι→ℕ} {A:ι→ℝ}

def editLimit (B:ℝ) (p:ℕ) := (p:ℝ)^(slope B/2)

theorem growth_control (g:Growth l N P) (ep:0<ε) (B M η:ℝ) :
    ∀ᶠ i in l, let n:=N i; let p:=P i; let e:=ε*scale N P i
      e≤1 ∧ cutoffLog 1 (η/4)≤log p ∧ capSize M*log p≤n ∧
      editBudget B (editLimit B p) n p≤e^2 := by
  have n0:Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp g.nt
  have pt := tendsto_atTop_mono' l g.le n0
  have lt : Tendsto (size P) l atTop := Real.tendsto_log_atTop.comp pt
  have es:=g.small.const_mul ε
  have cs:=g.small.const_mul (capSize M)
  rw [mul_zero] at es cs
  have a:0<slope B/6:=div_pos (slope_pos B) (by norm_num)
  filter_upwards [g.basic,es.eventually (gt_mem_nhds zero_lt_one),
    lt.eventually (eventually_ge_atTop (cutoffLog 1 (η/4))),
    cs.eventually (gt_mem_nhds zero_lt_one),g.sep.eventually (gt_mem_nhds a),
    lt.eventually (eventually_ge_atTop (1/ε))] with i b eu big small grow ee
  have nz:=b.2.1
  have pz:=nz.trans_le b.2.2.1
  have lb:=b.2.2.2.1
  have lp:=zero_lt_one.trans_le lb
  have cap:0<capSize M:=by unfold capSize;positivity
  have w:capSize M*(size P i)^2 ≤ (N i:ℝ):=by
    change capSize M*((size P i)^2/(N i:ℝ)) < 1 at small
    rw [←mul_div_assoc,div_lt_iff₀ nz,one_mul] at small
    exact small.le
  refine ⟨eu.le,big,(mul_le_mul_of_nonneg_left (by nlinarith : size P i≤(size P i)^2) cap.le).trans w,?_⟩
  have low:1/(N i:ℝ)≤ε*scale N P i:=by
    have e1:1≤ε*size P i:=by rw [mul_comm];exact (div_le_iff₀ ep).mp ee
    change 1/(N i:ℝ)≤ε*((size P i)^2/(N i:ℝ))
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (e1.trans (mul_le_mul_of_nonneg_left (by nlinarith) ep.le)) nz.le
  have eq:editLimit B (P i)*(decay B (P i))^2=decay B (P i):=by
    rw [editLimit,rpow_def_of_pos pz,decay,exponent,sq,←mul_assoc,←exp_add]
    rw [show log (P i)*(slope B/2)+ -(slope B/2*log (P i))=0 by ring,exp_zero,one_mul]
  have d:decay B (P i)≤(1/(N i:ℝ))^3:=by
    have z:=(div_lt_iff₀ lp).mp grow
    unfold Cone.size at z
    rw [decay,exponent,one_div,←exp_log nz,←exp_neg,←exp_nat_mul]
    apply exp_le_exp.mpr
    norm_num;linarith only [z]
  rw [editBudget,mul_assoc,eq]
  apply (mul_le_mul_of_nonneg_left d nz.le).trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) low 2)
  apply le_of_eq
  field_simp
  ring

end SelfNormalized.WildCube.Information
end
end

/-! ## The signed limit along varying laws and levels -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open EmpiricalCube Replica Cone
variable {M a ε:ℝ} {ι:Type*} {l:Filter ι} {N P:ι→ℕ} {A:ι→ℝ}

/-- In this class only the reference coordinates are independent. -/
structure Edited (X:RowLaw p) (B M:ℝ) : Prop where
  std : standardRows X
  mom : momentBound X 4 M
  pair : Coupled X (gaussianRows p) (editLimit B p)

def totalError (ν:ProbabilityMeasure ℝ) (n:ℕ) (X:RowLaw p) (a:ℝ) :=
  if h:p=0 then 0 else
    letI : NeZero p := ⟨h⟩
    signedError ν n X a

theorem total_eq [NeZero p] (X:RowLaw p) (a:ℝ) :
    totalError ν n X a = signedError ν n X a := by
  rw [totalError,dif_neg (NeZero.ne p)]

theorem limit_edits (h:matching ν B) (mp:3≤M) (g:Growth l N P)
    (lim:Tendsto A l (𝓝 a)) (hp:0<η) (ha:a∈Icc η (1-η))
    (hc:∀ᶠ i in l,A i∈Icc η (1-η)) (X:∀i,RowLaw (P i))
    (hx:∀ᶠ i in l,Edited (X i) B M) :
    Tendsto (fun i=>totalError ν (N i) (X i) (A i)/scale N P i)
      l (𝓝 (a*correction ν a)) := by
  let c := correction ν a
  have ap := hp.trans_le ha.1
  have au : a < 1 := by linarith [ha.2]
  suffices Tendsto (fun i => totalError ν (N i) (X i) (A i)/scale N P i - A i*c) l (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using this.add (lim.mul_const c)
  rw [Metric.tendsto_nhds]
  intro δ dp
  let C := 2+tailCost+6*scaleFactor 1 B (η/4)
  have cp : 0 < C := by have :=tailCost_pos; unfold C scaleFactor;positivity
  let ε := (δ/2)/C
  have eps : 0 < ε := by unfold ε;positivity
  have cd : C*ε < δ := by unfold ε;rw [mul_div_cancel₀ _ cp.ne'];linarith
  have near := (((lim.mul_const c).mul g.small).abs).add (g.small.const_mul (2*ε))
  rw [mul_zero,abs_zero,mul_zero,add_zero] at near
  filter_upwards [hc,g.basic,moving_mean h g lim ap au eps,g.tiny (half_pos eps) B,g.floor hp,
    near.eventually (gt_mem_nhds (half_pos hp)),hx,growth_control g eps B M η]
    with i hi b rank tiny fl z x cc
  have pp := b.2.1.trans_le b.2.2.1
  letI : NeZero (P i) := ⟨by exact_mod_cast pp.ne'⟩
  let s := scale N P i
  have sp : 0 < s := b.2.2.2.2.2
  have cen : |A i*c*s|+2*(ε*s) ≤ η/2 := by rw [←mul_assoc 2]; exact z.le
  rw [div_mul_eq_mul_div] at tiny
  have v:=sparse_displacement b.1 h hp hi (mul_pos eps sp) cc.1 cen fl tiny rank
    mp x.std x.mom x.pair (by unfold editLimit;positivity) cc.2.2.2 cc.2.1 cc.2.2.1
  rw [Real.dist_eq,sub_zero,total_eq]
  change |signedError ν (N i) (X i) (A i) / s - A i*c| < δ
  rw [div_sub' sp.ne',mul_comm s (A i*c),abs_div,abs_of_pos sp,div_lt_iff₀ sp]
  exact v.trans_lt (by rw [←mul_assoc]; exact mul_lt_mul_of_pos_right cd sp)

def residual (ν:ProbabilityMeasure ℝ) (n:ℕ) (X:RowLaw p) (a:ℝ) :=
  totalError ν n X a/sharpScale n p-a*correction ν a

theorem residual_zero (h:matching ν B) (mp:3≤M) (g:Growth l N P)
    (lim:Tendsto A l (𝓝 a)) (hp:0<η) (ha:a∈Icc η (1-η))
    (hc:∀ᶠ i in l,A i∈Icc η (1-η)) (X:∀i,RowLaw (P i))
    (hx:∀ᶠ i in l,Edited (X i) B M) :
    Tendsto (fun i=>residual ν (N i) (X i) (A i)) l (𝓝 0) := by
  have ap:=hp.trans_le ha.1
  have c:ContinuousAt (fun x:ℝ=>x*correction ν x) a:=by
    unfold correction
    fun_prop (disch:=positivity)
  have z:=(limit_edits h mp g lim hp ha hc X hx).sub (c.tendsto.comp lim)
  rw [sub_self] at z
  exact z

end SelfNormalized.WildCube.Information
end
end

/-! ## Uniform expansion and sharp finite-sample bounds -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open EmpiricalCube Cone
variable {M:ℝ}

/-- Uniform expansion over levels and row laws, with an independent
Gaussian reference. The observed coordinates may be dependent. -/
theorem edited_expansion (h : matching ν B) (mp:3≤M) (hp : 0 < η) {ε : ℝ} (ep : 0 < ε) :
    ∃ k : ℕ, ∀ n p : ℕ, k+2 ≤ n → n ≤ p →
      log n/log p ≤ 1/((k:ℝ)+1) → sharpScale n p ≤ 1/((k:ℝ)+1) →
      ∀ a ∈ Icc η (1-η), ∀X:RowLaw p, Edited X B M → |residual ν n X a| ≤ ε := by
  by_contra! bad
  choose N P r using bad
  choose A ha err using fun k => (r k).2.2.2.2
  choose W good fail using err
  obtain ⟨a,ha0,φ,mono,lim⟩ := isCompact_Icc.tendsto_subseq ha
  have ft := mono.tendsto_atTop
  have nt : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ N k by have := (r k).1;omega) tendsto_id
  have z : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have rt : Tendsto (fun k => log (N k)/Cone.size P k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => ?_) (fun k => (r k).2.2.1) z
    have np : 1 ≤ N k := by have := (r k).1;omega
    have pp := np.trans (r k).2.1
    exact div_nonneg (log_nonneg (by exact_mod_cast np)) (log_nonneg (by exact_mod_cast pp))
  have st : Tendsto (scale N P) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => ?_) (fun k => (r k).2.2.2.1) z
    unfold scale sharpScale
    positivity
  have g : Growth atTop (N ∘ φ) (P ∘ φ) :=
    ⟨nt.comp ft,Eventually.of_forall fun k => Nat.cast_le.mpr (r (φ k)).2.1,
       rt.comp ft,st.comp ft⟩
  have cv := residual_zero h mp g lim hp ha0 (Eventually.of_forall fun k => ha (φ k))
    (fun k=>W (φ k)) (Eventually.of_forall fun k=>good (φ k))
  obtain ⟨k,b⟩ := ((Metric.tendsto_nhds.mp cv) ε ep).exists
  rw [Real.dist_eq,sub_zero] at b
  exact not_le_of_gt (fail (φ k)) b.le

/-- Simultaneous upper and lower bounds, including the sign. -/
theorem edited_sharp_window (h : matching ν B) (mp:3≤M) (hp : 0 < η) (hu : η < 1/2) :
    ∃ k : ℕ, ∀ n p : ℕ, ∀ [NeZero p], k+2 ≤ n → n^(k+1) ≤ p →
      sharpScale n p ≤ 1/((k:ℝ)+1) → ∀ a ∈ Icc η (1-η), ∀X:RowLaw p, Edited X B M →
      -(fourthWeight ν)*sharpScale n p ≤ signedError ν n X a ∧
      signedError ν n X a ≤ -(η^2/2)*sharpScale n p := by
  obtain ⟨k,z⟩ := edited_expansion h mp hp (by positivity : 0 < η^2/2)
  refine ⟨k,?_⟩
  intro n p pp hn le sm a ha X data
  obtain ⟨np,sp,rat⟩ := large_power hn le
  have b := z n p hn np rat sm a ha X data
  rw [residual,total_eq] at b
  obtain ⟨x,y⟩ := abs_le.mp b
  obtain ⟨lo,hi⟩ := coeff_bounds h hp ha
  rw [←le_div_iff₀ sp,←div_le_iff₀ sp]
  constructor
  · nlinarith only [x,lo,hu,hp]
  linarith only [hi,y]

/-- Original logarithmic rate in the large dimension regime. -/
theorem edited_uniform_rate (h : matching ν B) (mp:3≤M) (hp : 0 < η) (hu : η < 1/2) :
    ∃ (K : ℕ) (C : ℝ), 1 ≤ K ∧ 0 < C ∧
      ∀ n p : ℕ, ∀ [NeZero n] [NeZero p], n^K ≤ p → ∀X:RowLaw p, Edited X B M →
      uniformError X (wildSingle (n:=n) ν .absolute) η ≤ C * bandRemainder n p := by
  obtain ⟨k,win⟩ := edited_sharp_window h mp hp hu
  let C := (k:ℝ)+2+fourthWeight ν
  have m := fourth_lower h
  have cp : 0 < C := by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) k]
  refine ⟨k+1,C,by omega,cp,?_⟩
  intro n p nn pp grow X data
  apply (uniform_iff hp hu X).mpr
  intro a ha
  have unit : |signedError ν n X a| ≤ 1 := by
    let A := {x : Rows n p | wildSingle ν .absolute x a}
    change |(sample X n).real A - a| ≤ 1
    have lo : 0 ≤ (sample X n).real A := measureReal_nonneg
    letI : IsProbabilityMeasure (sample X n) := Measure.pi.instIsProbabilityMeasure _
    have hi : (sample X n).real A ≤ 1 := measureReal_le_one
    exact abs_le.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩
  obtain ⟨low,b⟩ := lower_band n p
  by_cases hn : k+2 ≤ n
  · by_cases sm : sharpScale n p ≤ 1/((k:ℝ)+1)
    · obtain ⟨x,y⟩ := win n p hn grow sm a ha X data
      have sp := (large_power hn grow).2.1
      have d : fourthWeight ν*sharpScale n p ≤ C*bandRemainder n p :=
        mul_le_mul (by unfold C;linarith [Nat.cast_nonneg (α:=ℝ) k]) b sp.le cp.le
      rw [abs_of_nonpos (y.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) sp.le))]
      linarith only [x,d]
    · have k1 : (k:ℝ)+1 ≤ C := by unfold C;linarith
      have d := (one_div_le_one_div_of_le (by positivity) k1).trans ((le_of_not_ge sm).trans b)
      exact unit.trans (by rw [mul_comm];exact (div_le_iff₀ cp).mp d)
  have nz : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d : (n:ℝ) ≤ (k:ℝ)+2 := by exact_mod_cast le_of_not_ge hn
  have y := (one_div_le_one_div_of_le nz (show (n:ℝ) ≤ C by unfold C;linarith)).trans low
  exact unit.trans (by rw [mul_comm];exact (div_le_iff₀ cp).mp y)

end SelfNormalized.WildCube.Information
end
end

/-! ## The leading term and undercoverage at exponential dimension -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Information
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open EmpiricalCube Cone
variable {M γ ε:ℝ}

/-- The leading term is uniform both in the law and in the central level,
including all powers γ strictly between zero and one half. -/
theorem edited_exponential (h:matching ν B) (mp:3≤M) (hp:0<η)
    (gp:0<γ) (gu:γ<1/2) (ep:0<ε) :
    ∀ᶠ n:ℕ in atTop, let p:=gaussianDimension γ n
      letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
      ∀ (X:RowLaw p), Edited X B M → ∀ a∈Icc η (1-η),
      |signedError ν n X a / sharpScale n p -
        (1-fourthWeight ν)*(a*log (1/a))| ≤ ε := by
  obtain ⟨k,H⟩:=edited_expansion h mp hp ep
  filter_upwards [eventually_ge_atTop (k+2),dimension_above gp (k+1),
    small_scale gp gu (by positivity:0<1/((k:ℝ)+1))] with n hn dim sm
  let p:=gaussianDimension γ n
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  obtain ⟨np,_,rat⟩:=large_power hn dim
  intro _ X hx a ha
  have b:=H n p hn np rat sm a ha X hx
  rw [residual,total_eq,correction] at b
  rw [show (1-fourthWeight ν)*(a*log (1/a))=a*((1-fourthWeight ν)*log (1/a)) by ring]
  exact b

/-- At these dimensions all of the central levels undercover. -/
theorem edited_undercoverage (h:matching ν B) (mp:3≤M) (hp:0<η) (hu:η<1/2)
    (gp:0<γ) (gu:γ<1/2) :
    ∀ᶠ n:ℕ in atTop, let p:=gaussianDimension γ n
      letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
      ∀ (X:RowLaw p), Edited X B M → ∀ a∈Icc η (1-η),
        -(fourthWeight ν)*sharpScale n p ≤ signedError ν n X a ∧
        signedError ν n X a ≤ -(η^2/2)*sharpScale n p := by
  obtain ⟨k,H⟩:=edited_sharp_window h mp hp hu
  filter_upwards [eventually_ge_atTop (k+2),dimension_above gp (k+1),
    small_scale gp gu (by positivity:0<1/((k:ℝ)+1))] with n hn dim sm
  let p:=gaussianDimension γ n
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  intro _ X hx a ha
  exact H n p hn dim sm a ha X hx

end SelfNormalized.WildCube.Information
end
end
