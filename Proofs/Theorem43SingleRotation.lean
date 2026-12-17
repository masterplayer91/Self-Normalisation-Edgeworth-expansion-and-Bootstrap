import Theorem43SingleLeverage

/-!
# Ordinary single wild bootstrap for the absolute maximum

The results are in SelfNormalized.WildCube.Rotation.
The observed maximum and the fitted left quantile use the same sample.
The auxiliary map guard is used only inside the proof.

* dense_gaussian gives C (L² H⁵ / n + sqrt (H / p)) for a standardized
  Gaussian row with bounded spectrum. dense_second absorbs the second
  term when n² ≤ p L⁴ H⁹, including p at least n².
* sparse_second allows boundedly many changes per row in a coupling
  to such a Gaussian. Only the observed marginal fourth moments and
  standardization are used in addition to this coupling.
* entropy_second, bounded_second and small_likelihood give relaxed
  coverage rates for skewed data under separate comparison assumptions.
* transformed applies for n ≤ p with a square-root rate.
  bias_sufficient and bias_necessary relate coverage to the signed
  discrepancy of two means at deterministic radii.
* source_band controls the conditional CDF simultaneously in radius.
  conditional_second and gaussian_conditional use the true distribution
  of the observed statistic in both the CDF and fitted cutoff conclusions.

Here L = 1 + log p and H = 1 + log n. No growth ceiling on p is used.
The unrestricted upper bound in Theorem43Single is still unproved.
-/

/-! ## 1. Deleting one input from a map acting separately on columns -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

/-- A column map may use all the rows of one coordinate. -/
structure Columns (n p : ℕ) where
  g : Fin p → Vec n → Vec n
  meas : ∀j, Measurable (g j)

namespace Columns
variable (F:Columns n p)

def map (z:Rows n p) : Rows n p := fun i j=>F.g j (fun k=>z k j) i
theorem maps : Measurable F.map := measurable_pi_lambda _ fun i=>
  measurable_pi_lambda _ fun j=>(measurable_pi_apply i).comp ((F.meas j).comp
    (measurable_pi_lambda _ fun k=>(measurable_pi_apply j).comp (measurable_pi_apply k)))

structure Cap (ν:ProbabilityMeasure ℝ) (t u:ℝ) : Prop where
  nonneg : 0 ≤ u
  each : ∀(z:Rows n p) (j:Fin p),
    (weights ν n).real {w|t<score w (fun i=>F.map z i j)} ≤ u

theorem shift_skip (ν:ProbabilityMeasure ℝ) (x:Rows n p) (s t:ℝ) (i:Fin p)
    (z y:Fin p → Vec n) (h:∀ j, j≠i → z j=y j) :
    skipCDF 1 ν t i (F.map (shiftCols x s z))=skipCDF 1 ν t i (F.map (shiftCols x s y)) := by
  have eq (j:Fin p) (e:(1:Mat p) j i=0) :
      (fun k=>F.map (shiftCols x s z) k j)=(fun k=>F.map (shiftCols x s y) k j) := by
    have ji : j≠i:=by intro a;subst j;simp at e
    funext k
    simp [map,shiftCols,h j ji]
  unfold skipCDF
  congr 1
  ext w
  simp only [avoid,mem_setOf_eq]
  exact ⟨fun a j e=>(eq j e) ▸ a j e,fun a j e=>(eq j e).symm ▸ a j e⟩

variable [NeZero p]
theorem shift_control (h:F.Cap ν t u) (x:Rows n p) (s:ℝ) :
    let f := fun z=>wildCDF ν t (F.map (shiftCols x s z))
    let g := fun i z=>skipCDF 1 ν t i (F.map (shiftCols x s z))
    Control f g u 1 := by
  have m:=F.maps.comp (show Measurable (shiftCols x s) by unfold shiftCols;fun_prop)
  have load:=identity_load p
  refine ⟨(wildCDF_measurable ν t).comp m,fun _=>wildCDF_mem ν t _,
    fun i=>(skip_m 1 i t ν).comp m,fun _ _=>⟨measureReal_nonneg,measureReal_le_one⟩,
    ?_,fun z=>skip_total load ν t _,fun i z y a=>shift_skip F ν x s t i z y a⟩
  intro j z
  simp only [skip_eq]
  refine ⟨measureReal_nonneg,le_trans ?_ (h.each (shiftCols x s z) j)⟩
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro w ⟨hw,no⟩
  change t<score w (fun i=>F.map (shiftCols x s z) i j)
  apply lt_of_not_ge;intro g
  apply no;apply (passes_iff t _ w).mpr;intro l
  by_cases e:l=j
  · subst l;exact g
  exact hw l (by simp [Matrix.one_apply,e])

end Columns

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 2. Exponential moments with a deterministic shift -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open Information (exp_int exp_pair laplace convex_chain span)
open Dense.Transform (path path_m)
variable {u₀:ℝ}
variable [NeZero p] (G:Columns n p)
theorem shift_exp (h:G.Cap ν t u₀) (x:Rows n p) (s a:ℝ) (cap:|a| * u₀ ≤ 1) :
    let f:=fun z:Rows n p=>wildCDF ν t (G.map (x+s • z))
    (∫z,exp (a*(f z-(∫y,f y ∂arrayLaw n p))) ∂arrayLaw n p) ≤ exp (exp 1*a^2*u₀) := by
  intro f
  have m:Measurable f:=(wildCDF_measurable ν t).comp (G.maps.comp (by fun_prop:Measurable (fun z=>x+s • z)))
  let μ:=vecLaw (iidNormal n) p
  let flip:=fun z:Fin p→Vec n=> fun i j=>z j i
  have law:MeasurePreserving flip μ (arrayLaw n p):=sample_transpose p n
  have id : (∫z,f z ∂arrayLaw n p)=(∫z,f (flip z) ∂μ) := by
    rw [←law.map_eq,integral_map law.measurable.aemeasurable m.aestronglyMeasurable]
  have k:Measurable (fun z=>exp (a*(f z-(∫y,f (flip y) ∂μ)))):=by fun_prop
  rw [id,←law.map_eq,integral_map law.measurable.aemeasurable k.aestronglyMeasurable]
  exact laplace (iidNormal n) (G.shift_control h x s) h.nonneg cap

def inc (ν:ProbabilityMeasure ℝ) (t a:ℝ) (x y:Rows n p) :=
  exp (a*(wildCDF ν t (G.map x)-wildCDF ν t (G.map y)))

theorem inc_m {Z:Type*} [MeasurableSpace Z] {x y:Z→Rows n p} {a:ℝ}
    (mx:Measurable x) (my:Measurable y) : Measurable (fun z=>inc G ν t a (x z) (y z)) :=
  (measurable_const.mul (((wildCDF_measurable ν t).comp (G.maps.comp mx)).sub
    ((wildCDF_measurable ν t).comp (G.maps.comp my)))).exp

theorem inc_i {Z:Type*} [MeasurableSpace Z] {μ:Measure Z} [IsProbabilityMeasure μ]
    {x y:Z→Rows n p} {a:ℝ} (mx:Measurable x) (my:Measurable y) :
    Integrable (fun z=>inc G ν t a (x z) (y z)) μ := by
  apply (integrable_const (exp |a|)).mono' (inc_m G mx my).aestronglyMeasurable
  filter_upwards with z
  unfold inc
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  have l:=wildCDF_mem ν t (G.map (x z))
  have r:=wildCDF_mem ν t (G.map (y z))
  exact abs_le.mpr ⟨by linarith [l.1,r.2],by linarith [l.2,r.1]⟩

theorem local_pair (h:G.Cap ν t u₀) (x:Rows n p)
    (A D:Mat p) (s u a:ℝ) (cap:|2*a| *u₀≤1)
    (law:∀v:ℝ,v^2=u^2 → (s • (1:Mat p))*(s • (1:Mat p))ᵀ =
        D*Dᵀ+(v • A)*(v • A)ᵀ) :
    (∫w,inc G ν t a (x+comb A D (-u) w) (x+comb A D u w) ∂tw n p) ≤
      exp (exp 1*(2*a)^2*u₀) := by
  let f:=fun z:Rows n p=>wildCDF ν t (G.map (x+z))
  let m:=∫z,f (s • z) ∂arrayLaw n p

  let r:=fun b:ℝ=>fun z:Rows n p=>exp (b*(f z-m))
  have fm:Measurable f:=(wildCDF_measurable ν t).comp (G.maps.comp (measurable_const.add measurable_id))
  have rm (b):Measurable (r b):=by unfold r;fun_prop
  have q (v b:ℝ) (e:v^2=u^2) (c:|b| *u₀≤1) :
      Integrable (fun w=>r b (comb A D v w)) (tw n p) ∧
      (∫w,r b (comb A D v w) ∂tw n p) ≤ exp (exp 1*b^2*u₀) := by
    have l:=comb_law n A D s v (law v e)
    constructor
    · exact exp_int (fm.comp (comb_m ..)) (fun _=>wildCDF_mem ..) b m
    · rw [←integral_map l.measurable.aemeasurable (rm b).aestronglyMeasurable,l.map_eq,
        integral_map (show Measurable (fun z:Rows n p=>s • z) by fun_prop).aemeasurable
        (rm b).aestronglyMeasurable]
      exact shift_exp G h x s b c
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

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 3. Correlated Gaussian arrays along a rotation -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open Information (exp_int exp_pair laplace convex_chain span)
open Dense.Transform (path path_m)
variable {u₀:ℝ}
variable [NeZero p] (G:Columns n p)
theorem midpoint_exp {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (h:G.Cap ν t u₀) (b:ℝ) (cap:|2*b| *u₀≤1)
    (r:ℝ) (small:(sin r)^2*K ≤ κ) :
    (∫w,inc G ν t b (cos r • w.1+(-sin r) • w.2) (cos r • w.1+sin r • w.2)
      ∂twins (sample P n)) ≤ exp (exp 1*(2*b)^2*u₀) := by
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
  apply (integral_mono ih.integral_prod_left (integrable_const (exp (exp 1*(2*b)^2*u₀)))
    (fun z=>local_pair G h (push C z) A D (sqrt κ) s b cap law)).trans
  simp

theorem step_exp {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (h:G.Cap ν t u₀) (b:ℝ) (cap:|2*b| *u₀≤1)
    (a r:ℝ) (small:(sin r)^2*K ≤ κ) :
    (∫w,inc G ν t b (path a w) (path (a+2*r) w) ∂twins (sample P n)) ≤ exp (exp 1*(2*b)^2*u₀) := by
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
  exact midpoint_exp G rep sp kp h b cap r small


theorem path_mgf {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (h:G.Cap ν t u₀) (m:ℕ)
    (mp:1≤m) (b:ℝ) (cap:|2*((m:ℝ)*b)| *u₀≤1)
    (r:ℝ) (small:(sin r)^2*K ≤ κ) (last:(m:ℝ)*(2*r)=π/2) :
    (∫w,inc G ν t b w.1 w.2 ∂twins (sample P n)) ≤
      exp (exp 1*(2*((m:ℝ)*b))^2*u₀) := by
  let μ:=twins (sample P n)
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure μ:=Measure.prod.instIsProbabilityMeasure _ _
  let θ:=fun i:ℕ=>(i:ℝ)*(2*r)
  let E:=fun i:ℕ=>fun w:Rows n p × Rows n p=>inc G ν t (m*b) (path (θ i) w) (path (θ (i+1)) w)
  have ie(i:ℕ):Integrable (E i) μ:=inc_i G (path_m ..) (path_m ..)
  have ub(i:ℕ):(∫ w,E i w ∂μ)≤exp (exp 1*(2*((m:ℝ)*b))^2*u₀) := by
    have id:θ (i+1)=θ i+2*r:=by unfold θ;push_cast;ring
    unfold E;rw [id];exact step_exp G rep sp kp h _ cap _ r small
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

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 4. Exponential comparison about the mean -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open Information (exp_int exp_pair laplace convex_chain span)
open Dense.Transform (path path_m)
variable {u₀:ℝ}
variable [NeZero p] {P Q:RowLaw p} {A:Mat p}

def cost (κ K u₀:ℝ) := exp 1*(2*span κ K)^2*u₀

theorem reference_mgf (rep:Representation Q A) (sp:spectralBounds Q κ K) (kp:0<κ)
    (ku:κ≤K) (G:Columns n p) (h:G.Cap ν t u₀) (s:ℝ)
    (cap:|s| *cost κ K u₀≤1) :
    let f:= fun x=> wildCDF ν t (G.map x)
    (∫x,exp (s*(f x-∫y,f y ∂sample Q n)) ∂sample Q n) ≤
      exp (s^2*cost κ K u₀) := by
  intro f
  let μ:=sample Q n
  haveI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have fm:Measurable f:=(wildCDF_measurable ν t).comp G.maps
  have fr:∀x,f x ∈ Icc (0:ℝ) 1:=fun _=>wildCDF_mem ..
  let m:=∫y,f y ∂μ
  have iid: (∫x,exp (s*(f x-m)) ∂μ) ≤
      (∫w,inc G ν t s w.1 w.2 ∂twins (sample Q n)) := by
    let b:=s
    let H:=fun w:Rows n p × Rows n p=> exp (b*(f w.1-f w.2))
    have hi:Integrable H (μ.prod μ):=inc_i G measurable_fst measurable_snd
    change _ ≤ ∫w,H w ∂μ.prod μ
    have fi:Integrable f μ:=good_int μ fm fr
    rw [integral_prod H hi]
    apply integral_mono (exp_int fm fr b m)
      hi.integral_prod_left
    intro x
    let c:=exp (b*(f x-m))
    have e:Integrable (fun y=>H (x,y)) μ:=exp_int fm
      fr (-b) (f x) |>.congr (ae_of_all _ (fun y=>by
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
  obtain ⟨m,r,mp,small,last,bd⟩:=steps kp ku
  change (m:ℝ)≤span κ K at bd
  have zp:0≤u₀:=h.nonneg
  have mn:1≤(m:ℝ):=by exact_mod_cast mp
  have z:2*(m:ℝ) ≤ exp 1*(2*span κ K)^2 := by
    apply (show 2*(m:ℝ)≤2*span κ K by linarith).trans
    have w:1≤2*span κ K:=by linarith
    exact (le_self_pow₀ w (by decide:(2:ℕ)≠0)).trans (le_mul_of_one_le_left
      (sq_nonneg _) (Real.one_le_exp (by norm_num)))
  have cs:|2*((m:ℝ)*s)| *u₀≤1:=by
    rw [←mul_assoc,abs_mul,abs_of_nonneg (show 0≤2*(m:ℝ) by positivity)]
    rw [mul_comm _ |s|,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z zp) (abs_nonneg s)).trans cap
  apply iid.trans
  apply (path_mgf G rep sp kp h m mp s cs r small last).trans
  apply exp_le_exp.mpr
  rw [cost,←mul_assoc (2:ℝ) _ s,mul_pow _ s]
  have w:=pow_le_pow_left₀ (by positivity:0≤2*(m:ℝ))
    (mul_le_mul_of_nonneg_left bd (by norm_num)) 2
  linarith only [mul_le_mul_of_nonneg_right w
    (show 0≤exp 1*s^2*u₀ by positivity)]

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 5. A single set of discarded columns for all larger radii -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open Leverage (colPrice adaptive adaptive_price deletion dominates)

def charge (ν:ProbabilityMeasure ℝ) (t:ℝ) (z:Vec n) :=
  (weights ν n).real {w|t≤score w z}

theorem charge_m (ν:ProbabilityMeasure ℝ) (t:ℝ):
    Measurable (charge (n:=n) ν t):=by
  have m:MeasurableSet {z:Vec n×Vec n | t≤score z.2 z.1}:=
    measurableSet_le measurable_const (by unfold score;fun_prop)
  exact (measurable_measure_prodMk_left (ν:=weights ν n) m).ennreal_toReal

/-- Auxiliary column map in the concentration argument only. -/
def guard (n p:ℕ) (ν:ProbabilityMeasure ℝ) (t u:ℝ):Columns n p where
  g :=fun _ z=>if u < charge ν t z then 0 else z
  meas :=fun _=>Measurable.ite (measurableSet_lt measurable_const (charge_m ν t))
    measurable_const measurable_id

theorem capped (n p:ℕ) (ν:ProbabilityMeasure ℝ) (tp:0≤t) (up:0≤u):
    (guard n p ν t u).Cap ν t u:=by
  refine ⟨up,?_⟩
  intro z j
  by_cases c:u<charge ν t (fun k=>z k j)
  · simpa [Columns.map,guard,c,score,not_lt.mpr tp] using up
  simp only [Columns.map,guard,if_neg c]
  apply le_trans _ (le_of_not_gt c)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w hw
  exact show t≤score w (fun i=>z i j) from le_of_lt hw

def restrictTo (ν:ProbabilityMeasure ℝ) (t u:ℝ) (F:Columns n p):Columns n p where
  g:=fun j=> (guard n p ν t u).g j ∘ F.g j
  meas:=fun j=>((guard n p ν t u).meas j).comp (F.meas j)

theorem restricted (F:Columns n p) (ν:ProbabilityMeasure ℝ) (tp:0≤t) (up:0≤u):
    (restrictTo ν t u F).Cap ν t u:=
  ⟨up,fun z j=>(capped n p ν tp up).each (F.map z) j⟩

variable [NeZero p] {A d:ℝ}

/-- This bound controls *all* new thresholds v ≥ t by one discarded set. -/
theorem discard {x:Rows n p} (ok:adaptive ν t A d x):
    ∃J:Finset (Fin p),deletion x ((guard n p ν t (2*A/p)).map x) J ∧
    A*((J.card:ℝ)/p) ≤ A*d ∧
    ∀v:ℝ,t≤v→ |wildCDF ν v x-wildCDF ν v ((guard n p ν t (2*A/p)).map x)|≤2*A*d:=by
  let J:=Finset.univ.filter fun j=>2*A/p<colPrice ν t x j
  have inJ (j):j∈J ↔ 2*A/p<charge ν t (fun k=>x k j):=by
    simp only [J,Finset.mem_filter,Finset.mem_univ,true_and];rfl
  have del:deletion x ((guard n p ν t (2*A/p)).map x) J:=by
    constructor
    · intro j h i
      simp only [Columns.map,guard,if_neg (mt (inJ j).mpr h)]
    intro j h i
    simp only [Columns.map,guard,if_pos ((inJ j).mp h),Pi.zero_apply]
  have sm:(J.card:ℝ)*(2*A/p)≤A*((J.card:ℝ)/p+d):=by
    have b:=(Finset.sum_le_sum (s:=J) fun j h=>
      show 2*A/p≤colPrice ν t x j from ((inJ j).mp h).le).trans (ok J)
    simpa only [Finset.sum_const,nsmul_eq_mul] using b
  rw [←mul_div_assoc,show (J.card:ℝ)*(2*A)/p=2*A*(J.card/p) by ring] at sm
  refine ⟨J,del,by linarith only [sm],?_⟩
  intro v hv
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (dominates del ν v))]
  exact (adaptive_price ok hv J del.1).trans (by linarith only [sm])

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 6. Two-sided tail estimate for the bounded column map -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

variable [NeZero p] {Q:RowLaw p} {A:Mat p}

theorem concentration (rep:Representation Q A) (spc:spectralBounds Q κ K) (kp:0<κ)
    (ku:κ≤K) (G:Columns n p) (h:G.Cap ν t u)
    {L e:ℝ} (lp:0<L) (ep:0<e) (eu:e≤1) (small:64*L*cost κ K u≤e^2) :
    let μ:=sample Q n
    let f:= fun x=> wildCDF ν t (G.map x)
    μ.real {x|e/2≤|f x-(∫y,f y ∂μ)|}≤2*exp (-3*L):=by
  intro μ f
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have fm:Measurable f:=(wildCDF_measurable ν t).comp G.maps
  have fr:∀x,f x ∈ Icc (0:ℝ) 1:=fun _=>wildCDF_mem ..
  let v:=cost κ K u
  have vp:0≤v:=by have :=h.nonneg;unfold v cost;positivity
  let m:=∫ y,f y ∂μ
  let s:=8*L/e
  have sp:0<s:=by unfold s;positivity
  have se:s*(e/2)=4*L:=by unfold s;field_simp;ring
  change 64*L*v≤e^2 at small
  have s1:s*v≤1:=by
    rw [show s=8*L/e from rfl,div_mul_eq_mul_div,div_le_iff₀ ep]
    linarith only [small,show e^2≤e by nlinarith,mul_nonneg lp.le vp]
  have cb:s^2*v≤L:=by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ep)
    rw [show s^2*v*e^2=L*(64*L*v) by unfold s;field_simp;ring]
    exact mul_le_mul_of_nonneg_left small lp.le
  let Y:=fun x=>f x-m
  have cap (a:ℝ) (ha:|a|=s):mgf Y μ a≤exp L:=by
    apply (reference_mgf rep spc kp ku G h a (show |a| *v≤1 by rw [ha];exact s1)).trans
    rw [←sq_abs a,ha]
    exact exp_le_exp.mpr cb
  have pos:=measure_ge_le_exp_mul_mgf (μ:=μ) (X:=Y) (e/2) sp.le
    (Information.exp_int fm fr s m)
  have neg:=measure_le_le_exp_mul_mgf (μ:=μ) (X:=Y) (-(e/2)) (neg_nonpos.mpr sp.le)
    (Information.exp_int fm fr (-s) m)
  have r:=pos.trans (mul_le_mul_of_nonneg_left (cap s (abs_of_pos sp)) (exp_nonneg _))
  have l:=neg.trans (mul_le_mul_of_nonneg_left (cap (-s) ((abs_neg _).trans (abs_of_pos sp))) (exp_nonneg _))
  rw [←exp_add,neg_mul,se,show -(4*L)+L= -3*L by ring] at r
  rw [←exp_add,show -(-s)* -(e/2)+L= -3*L by linarith only [se]] at l
  rw [two_mul]
  apply le_trans _ ((measureReal_union_le ..).trans (add_le_add r l))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  change e/2 ≤ |Y x| at hx
  exact (le_abs.mp hx).imp id (fun h=>by change Y x≤-_;linarith)

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 7. The difference between the true and auxiliary conditional CDFs -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}

/-- A source may have dense correlations. Its spectral constants need
not coincide with the two constants for the target rows. -/
def Source (n:ℕ) (Q:RowLaw p) (l r:ℝ):Prop:=
  ∃ (U:RowLaw p) (F:Mat p) (G:Columns n p),Representation U F ∧ spectralBounds U l r ∧
    MeasurePreserving G.map (sample U n) (sample Q n)

theorem source_map {F:Mat p} (rep:Representation U F) (sp:spectralBounds U l r)
    (G:Dense.Transform p) (law:MeasurePreserving G.row (U:Measure (Vec p)) (Q:Measure (Vec p))) :
    Source n Q l r:=by
  let J:Columns n p:=⟨fun j z i=>G.g j (z i),
    fun j=>measurable_pi_lambda _ fun i=>(G.meas j).comp (measurable_pi_apply _)⟩
  exact ⟨U,F,J,rep,sp,G.sample_law law n⟩

theorem gaussian_source {F:Mat p} (rep:Representation Q F) (sp:spectralBounds Q l r):
    Source n Q l r:=
  source_map rep sp ⟨fun _=>id,fun _=>measurable_id⟩ (MeasurePreserving.id _)

variable [NeZero p]

def reduced (ν:ProbabilityMeasure ℝ) (t A:ℝ) (x:Rows n p):=
  wildCDF ν t ((guard n p ν t (2*A/p)).map x)
theorem red_meas (ν:ProbabilityMeasure ℝ) (t A:ℝ):
    Measurable (reduced (n:=n) (p:=p) ν t A):=
  (wildCDF_measurable ν t).comp (Columns.maps _)
theorem red_mem (ν:ProbabilityMeasure ℝ) (t A:ℝ) (x:Rows n p):
    reduced ν t A x∈Icc (0:ℝ) 1:=wildCDF_mem ..

def redMean (ν:ProbabilityMeasure ℝ) (n:ℕ) (Q:RowLaw p) (t A:ℝ) :=
  ∫x,reduced ν t A x ∂sample Q n

theorem red_comparison (ap:0<A) (dp:0≤d)
    (exc:(sample Q n).real {x|¬adaptive ν t A d x}≤C*d):
    |meanCDF ν n Q t-redMean ν n Q t A|≤(2*A+C)*d:=by
  let μ:=sample Q n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have yi:=good_int μ (wildCDF_measurable ν t) (wildCDF_mem ν t)
  have fi:=good_int μ (red_meas ν t A) (red_mem ν t A)
  have z:=ScaleMix.average μ (a:=0) (yi.sub fi) (Leverage.adap_m ν t A d)
    (fun x hx=>show |(wildCDF (p:=p) (n:=n) ν t - reduced (p:=p) (n:=n) ν t A) x-0|≤2*A*d by
      obtain ⟨_,_,_,f⟩:=discard (show adaptive ν t A d x from not_not.mp hx)
      rw [sub_zero];exact f _ le_rfl)
    (fun x=>show |(wildCDF (p:=p) (n:=n) ν t - reduced (p:=p) (n:=n) ν t A) x-0|≤1 by
      simpa using ScaleMix.unit_dist (wildCDF_mem ν t x) (red_mem ν t A x)) (by positivity)
  simp only [Pi.sub_apply,integral_sub yi fi,sub_zero] at z
  rw [add_mul]
  exact z.trans (add_le_add le_rfl exc)

def redEvent (ν:ProbabilityMeasure ℝ) (n:ℕ) (Q:RowLaw p) (t A e:ℝ) :=
  {x:Rows n p|e/2≤|reduced ν t A x-redMean ν n Q t A|}

theorem remove_guard (ν:ProbabilityMeasure ℝ) (ap:0<A) (dp:0≤d)
    (exc:(sample P n).real {x|¬adaptive ν t A d x}≤C*d)
    (ref:(sample Q n).real {x|¬adaptive ν t A d x}≤C*d)
    (slack:(4*A+C)*d≤e/2):
    (sample P n).real (away ν n Q t e) ≤
      (sample P n).real (redEvent ν n Q t A e)+C*d:=by
  have z:=red_comparison ap dp ref
  apply le_trans _ ((measureReal_union_le ..).trans (add_le_add le_rfl exc))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  by_cases bad:¬adaptive ν t A d x
  · exact Or.inr bad
  obtain ⟨_,_,_,f⟩:=discard (not_not.mp bad)
  have v:|wildCDF ν t x-reduced ν t A x|≤2*A*d:=f _ le_rfl
  change e≤|wildCDF ν t x-meanCDF ν n Q t| at hx
  rw [abs_sub_comm] at z
  have k:=hx.trans ((abs_sub_le _ (reduced ν t A x) _).trans (add_le_add v
    ((abs_sub_le _ (redMean ν n Q t A) _).trans (add_le_add le_rfl z))))
  left;change e/2≤_
  linarith only [k,slack]

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 8. Exponential moments and relative entropy -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}

variable [NeZero p]

theorem red_mgf (src:Source n Q l r) (lp:0<l) (lr:l≤r) (tp:0≤t) (ap:0<A)
    (s:ℝ) (cap:|s| *cost l r (2*A/p)≤1):
    (∫x,exp (s*(reduced ν t A x-redMean ν n Q t A)) ∂sample Q n)≤
      exp (s^2*cost l r (2*A/p)):=by
  obtain ⟨U,F,G,rep,sp,m⟩:=src
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have mm:Measurable (fun x:Rows n p=>exp (s*(reduced ν t A x-redMean ν n Q t A))):=
    (measurable_const.mul ((red_meas ν t A).sub_const _)).exp
  rw [←m.map_eq,integral_map m.measurable.aemeasurable mm.aestronglyMeasurable,redMean,
    ←m.map_eq,integral_map m.measurable.aemeasurable (red_meas ν t A).aestronglyMeasurable]
  exact reference_mgf rep sp lp lr _ (restricted G ν tp (show 0≤2*A/p by positivity)) s cap

theorem red_prob (src:Source n Q l r) (lp:0<l) (lr:l≤r)
    (ν:ProbabilityMeasure ℝ) (tp:0≤t) (ap:0<A) (pos:0<L) (ep:0<e) (eu:e≤1)
    (small:64*L*cost l r (2*A/p)≤e^2):
    (sample Q n).real (redEvent ν n Q t A e)≤2*exp (-3*L):=by
  obtain ⟨U,F,G,rep,sp,m⟩:=src
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have mm:MeasurableSet (redEvent ν n Q t A e):=measurableSet_le measurable_const
    ((red_meas ν t A).sub_const _).abs
  rw [measureReal_def,←m.measure_preimage mm.nullMeasurableSet,redEvent,redMean,
    ←m.map_eq,integral_map m.measurable.aemeasurable (red_meas ν t A).aestronglyMeasurable]
  exact concentration rep sp lp lr _ (restricted G ν tp (show 0≤2*A/p by positivity)) pos ep eu small

def factor (l r A:ℝ):=cost l r (2*A)
theorem factor_pos (l r:ℝ) (ap:0<A):0<factor l r A:=by
  unfold factor cost Information.span;positivity

theorem red_kl (src:Source n Q l r) (lp:0<l) (lr:l≤r)
    (kl:Information.entropyLE (P:Measure (Vec p)) (Q:Measure (Vec p)) d)
    (ν:ProbabilityMeasure ℝ) (tp:0≤t) (ap:0<A) (ep:0<e) (eu:e≤1)
    (small:((n:ℝ)*d+2)/p≤e^3):
    (sample P n).real (redEvent ν n Q t A e)≤16*factor l r A*e:=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure (sample Q n):=Measure.pi.instIsProbabilityMeasure _
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have fp:=factor_pos l r ap
  have cp:0<cost l r (2*A/p):=by unfold cost Information.span;positivity
  have k:Information.entropyLE (sample P n) (sample Q n) ((n:ℝ)*d):=kl.sample n
  have b:=Information.transfer k cp (half_pos ep) (by linarith) (red_meas ν t A)
    (red_mem ν t A) (red_mgf src lp lr tp ap)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (half_pos ep))
  apply b.trans
  have id:cost l r (2*A/p)=factor l r A/p:=by unfold factor cost;ring
  rw [id,show 4*(factor l r A/p)*(n*d+2)=(4*factor l r A)*((n*d+2)/p) by ring]
  exact (mul_le_mul_of_nonneg_left small (by positivity:0≤4*factor l r A)).trans_eq (by ring)

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 9. Changing the sampling law at one radius -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}

open OrdinaryWildThreeHalves.Move (design)
def loss (n:ℕ) (d:ℝ):=1+log n+d

theorem loss_ge (n:ℕ) [NeZero n] (dn:0≤d):1≤loss n d:=
  (le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos n:1≤(n:ℝ)))).trans
    (le_add_of_nonneg_right dn)

/-- Comparison of probabilities on a typical set. This includes the
identity map when the two measures agree and both costs are zero. -/
def Dom (n:ℕ) (P Q:RowLaw p) (d δ:ℝ):Prop:=
  ∀E:Set (Rows n p),MeasurableSet E→(sample P n).real E≤exp d*(sample Q n).real E+δ
theorem dom_self (n:ℕ) (P:RowLaw p):Dom n P P 0 0:=fun E _=>by simp

def Observe (n:ℕ) (P Q:RowLaw p) (e:ℝ):Prop:=
  (∃d:ℝ,0≤d ∧ Dom n P Q d e ∧ loss n d/p≤e^2) ∨
  (∃d:ℝ,Information.entropyLE (P:Measure (Vec p)) (Q:Measure (Vec p)) d ∧
    (n*d+2)/p≤e^3)

def width (l r A C:ℝ):=1+2*(4*A+C)+8*√(factor l r A)

theorem width_ge (l r:ℝ) (ap:0<A) (cp:0<C):
    1≤width l r A C ∧ 2*(4*A+C)≤width l r A C ∧
    64*factor l r A≤(width l r A C)^2:=by
  have b:8*√(factor l r A)≤width l r A C:=by unfold width;linarith
  refine ⟨by unfold width;linarith [sqrt_nonneg (factor l r A)],
    by unfold width;linarith [sqrt_nonneg (factor l r A)],?_⟩
  have w:=pow_le_pow_left₀ (by positivity) b 2
  rw [mul_pow,sq_sqrt (factor_pos l r ap).le] at w
  linarith only [w]

variable [NeZero n] [NeZero p]
theorem compare_red (src:Source n Q l r) (lp:0<l) (lr:l≤r)
    (ν:ProbabilityMeasure ℝ) (tp:0≤t) (ap:0<A) (ep:0<e) (eu:e≤1)
    {q:ℝ} (qp:0<q) (qe:q≤e) (var:64*factor l r A*q^2≤e^2)
    (low:1/(n:ℝ)≤e) (obs:Observe n P Q q):
    (sample P n).real (redEvent ν n Q t A e)≤(3+16*factor l r A)*e:=by
  have fp:=factor_pos l r ap
  rcases obs with ⟨d,dn,dom,level⟩ | ⟨d,kl,level⟩
  · have mm:MeasurableSet (redEvent ν n Q t A e):=measurableSet_le measurable_const
      ((red_meas ν t A).sub_const _).abs
    have bound:64*loss n d*cost l r (2*A/p)≤e^2:=by
      rw [show 64*loss n d*cost l r (2*A/p)=64*factor l r A*(loss n d/p) by
        unfold factor cost;ring]
      exact (mul_le_mul_of_nonneg_left level (by positivity)).trans var
    have z:=red_prob src lp lr ν tp ap (zero_lt_one.trans_le (loss_ge n dn)) ep eu bound
    apply (dom _ mm).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left z (exp_nonneg _)) qe).trans
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    have v:exp d*exp (-3*loss n d)≤e:=by
      rw [←exp_add]
      apply le_trans _ low
      rw [one_div,←exp_log np,←exp_neg]
      apply exp_le_exp.mpr
      unfold loss
      linarith only [dn,log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n)]
    linarith only [v,mul_pos fp ep]
  apply (red_kl src lp lr kl ν tp ap ep eu (level.trans (pow_le_pow_left₀ qp.le qe _))).trans
  linarith only [ep]

theorem pointwise (src:Source n Q l r) (lp:0<l) (lr:l≤r)
    (ap:0<A) (cp:0<C) (tp:0≤t) {q:ℝ}
    (exc:(sample P n).real {x|¬adaptive ν t A (cubic n p) x}≤C*cubic n p)
    (ref:(sample Q n).real {x|¬adaptive ν t A (cubic n p) x}≤C*cubic n p)
    (small:cubic n p≤q) (obs:Observe n P Q q)
    (eu:width l r A C*q≤1):
    (sample P n).real (away ν n Q t (width l r A C*q))≤
      (3+16*factor l r A+C)*(width l r A C*q):=by
  have dp:=(cube_cost n p).2.2
  have qp:=dp.trans_le small
  obtain ⟨w1,w2,w3⟩:=width_ge l r ap cp
  have qe:=le_mul_of_one_le_left qp.le w1
  have slack: (4*A+C)*cubic n p≤width l r A C*q/2:=by
    have v:=mul_le_mul w2 small dp.le (zero_le_one.trans w1)
    linarith only [v]
  apply (remove_guard ν ap dp.le exc ref slack).trans
  rw [add_mul (3+_)]
  refine add_le_add (compare_red src lp lr ν tp ap (qp.trans_le qe) eu qp qe ?_
    ((cube_cost n p).1.trans (small.trans qe)) obs) (mul_le_mul_of_nonneg_left (small.trans qe) cp.le)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right w3 (sq_nonneg _)

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 10. Two ways to limit the number of differing entries -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

/-- Only the number of disagreements is counted. No bound on their
sizes or on the moments of the intermediate law U is imposed here. -/
def Aligned (n:ℕ) (P U:RowLaw p) (q:ℝ):Prop:=
  ∃μ:Measure (Vec p × Vec p), IsProbabilityMeasure μ ∧
    MeasurePreserving Prod.fst μ (P:Measure (Vec p)) ∧
    MeasurePreserving Prod.snd μ (U:Measure (Vec p)) ∧
    (Measure.pi fun _:Fin n=>μ).real {z|(p:ℝ)*q<∑i,changes (z i).1 (z i).2}≤q

def Bounded (P U:RowLaw p) (m:ℝ):Prop:=
  ∃μ:Measure (Vec p × Vec p), IsProbabilityMeasure μ ∧
    MeasurePreserving Prod.fst μ (P:Measure (Vec p)) ∧
    MeasurePreserving Prod.snd μ (U:Measure (Vec p)) ∧
    ∀ᵐz ∂μ,changes z.1 z.2≤m

def Close (n:ℕ) (P Q:RowLaw p) (q:ℝ):Prop:=
  ∃U:RowLaw p,Aligned n P U q ∧ Observe n U Q q

theorem aligned_max (pair:Bounded P U m) (qn:0≤q) (small:(n:ℝ)*m≤p*q):
    Aligned n P U q:=by
  obtain ⟨μ,mi,hx,hy,b⟩:=pair
  refine ⟨μ,mi,hx,hy,?_⟩
  let ξ:=Measure.pi fun _:Fin n=>μ
  have all:∀ᵐz ∂ξ,∀i,changes (z i).1 (z i).2≤m:=
    ae_all_iff.mpr fun i=>(Information.marginal (μ:=μ) i).quasiMeasurePreserving.ae b
  have zero:ξ {z|(p:ℝ)*q<∑i,changes (z i).1 (z i).2}=0:=by
    apply measure_mono_null_ae (t:=∅) _ (measure_empty)
    filter_upwards [all] with z hz
    intro h
    have w:(∑i,changes (z i).1 (z i).2)≤↑n*m:=by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (Finset.sum_le_sum (s:=Finset.univ) fun i _=>hz i)
    exact False.elim (not_lt_of_ge (w.trans small) h)
  rw [measureReal_def,zero,ENNReal.toReal_zero]
  exact qn

variable [NeZero p]

theorem aligned_mean (pair:Coupled P U m) (qp:0<q) (small:(n:ℝ)*m≤p*q^2):
    Aligned n P U q:=by
  obtain ⟨μ,mi,hx,hy,b⟩:=pair
  refine ⟨μ,mi,hx,hy,?_⟩
  let ξ:=Measure.pi fun _:Fin n=>μ
  let f:=fun z:Fin n→Vec p × Vec p=>∑i,changes (z i).1 (z i).2
  let E:={z|(p:ℝ)*q<f z}
  letI:IsProbabilityMeasure ξ:=Measure.pi.instIsProbabilityMeasure _
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have me:MeasurableSet E:=measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun i _=>changes_m.comp (measurable_pi_apply i))
  have ai:Integrable f ξ:=(Information.count_cost b n).1
  have bound:(∫z,E.indicator (fun _=>(p:ℝ)*q) z ∂ξ)≤∫z,f z ∂ξ:=by
    apply integral_mono ((integrable_const _).indicator me) ai
    intro z
    by_cases h:z∈E
    · rw [indicator_of_mem h];exact le_of_lt (show (p:ℝ)*q<f z from h)
    rw [indicator_of_not_mem h]
    exact Finset.sum_nonneg (fun _ _=>(Information.changes_bound ..).1)
  rw [integral_indicator me,setIntegral_const,smul_eq_mul] at bound
  have v:=bound.trans ((Information.count_cost b n).2.trans small)
  change ξ.real E≤q
  apply le_of_mul_le_mul_right _ (mul_pos pp qp)
  exact v.trans_eq (by ring)

theorem self_aligned (P:RowLaw p) (n:ℕ) (qp:0<q):Aligned n P P q:=
  aligned_mean (Information.coupled_self P) qp (by simp;positivity)

theorem self_close (P:RowLaw p) (n:ℕ) (qp:0<q)
    (dim:(1+log n)/p≤q^2):Close n P P q:=by
  refine ⟨P,self_aligned P n qp,Or.inl ⟨0,le_rfl,?_,by simpa [loss]⟩⟩
  intro E he
  simpa using le_add_of_nonneg_right (a:=(sample P n).real E) qp.le

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 11. Moving the auxiliary CDF between arrays -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

variable [NeZero p]

theorem one_side {x y:Rows n p} (tp:0≤t) (ap:0<A) (ν:ProbabilityMeasure ℝ)
    (J:Finset (Fin p)) (same:∀j,j∉J→∀i,x i j=y i j):
    reduced ν t A y-reduced ν t A x≤J.card*(2*A/p):=by
  let T:=guard n p ν t (2*A/p)
  let E:=fun j=>{w:Vec n|t<score w (fun i=>T.map x i j)}
  have sub:accepted (T.map y) t⊆accepted (T.map x) t ∪ ⋃j∈J,E j:=by
    intro w hw
    by_cases yes:w∈accepted (T.map x) t
    · exact Or.inl yes
    right
    have no:¬∀j,score w (fun i=>T.map x i j)≤t:=mt (passes_iff t (T.map x) w).mpr yes
    obtain ⟨j,bad⟩:=not_forall.mp no
    have mem:j∈J:=by
      by_contra ng
      apply bad
      have eq:(fun i=>T.map x i j)=(fun i=>T.map y i j):=by
        simp only [Columns.map,same j ng]
      rw [eq]
      exact (passes_iff t (T.map y) w).mp hw j
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨mem,lt_of_not_ge bad⟩⟩
  have c:=capped n p ν tp (show 0≤2*A/p by positivity)
  unfold reduced
  rw [accepted_prob,accepted_prob,sub_le_iff_le_add']
  apply (measureReal_mono (μ:=weights ν n) sub).trans
  apply (measureReal_union_le ..).trans
  apply add_le_add le_rfl
  apply (measureReal_biUnion_finset_le J E).trans
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=J) (fun j _=>c.each x j)

theorem edit {x y:Rows n p} (tp:0≤t) (ap:0<A) (ν:ProbabilityMeasure ℝ)
    (small:(∑i,changes (x i) (y i))≤(p:ℝ)*q):
    |reduced ν t A x-reduced ν t A y|≤2*A*q:=by
  obtain ⟨J,jc,same⟩:=Leverage.changed_set x y
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have b:=mul_le_mul_of_nonneg_right (jc.trans small) (show 0≤2*A/p by positivity)
  rw [show (p:ℝ)*q*(2*A/p)=2*A*q by field_simp;ring] at b
  have l:=one_side tp ap ν J same
  have r:=one_side tp ap ν J (fun j hj i=>(same j hj i).symm)
  exact abs_le.mpr ⟨by linarith only [l,b],r.trans b⟩

theorem edit_cross (tp:0≤t) (ap:0<A) (ν:ProbabilityMeasure ℝ) (Q:RowLaw p)
    (pair:Aligned n P U q) (e:ℝ):
    (sample P n).real (redEvent ν n Q t A (e+4*A*q))≤(sample U n).real (redEvent ν n Q t A e)+q:=by
  obtain ⟨μ,mi,fst,snd,small⟩:=pair
  let ξ:=Measure.pi fun _:Fin n=>μ
  let X:=fun z:Fin n→Vec p × Vec p=>fun i=>(z i).1
  let Y:=fun z:Fin n→Vec p × Vec p=>fun i=>(z i).2
  have hx:MeasurePreserving X ξ (sample P n):=measurePreserving_pi _ _ (fun _=>fst)
  have hy:MeasurePreserving Y ξ (sample U n):=measurePreserving_pi _ _ (fun _=>snd)
  have ms (u):MeasurableSet (redEvent ν n Q t A u):=
    measurableSet_le measurable_const ((red_meas ν t A).sub_const _).abs
  letI:IsProbabilityMeasure ξ:=Measure.pi.instIsProbabilityMeasure _
  rw [measureReal_def,measureReal_def,←hx.measure_preimage (ms _).nullMeasurableSet,
    ←hy.measure_preimage (ms _).nullMeasurableSet]
  apply le_trans _ ((measureReal_union_le ..).trans (add_le_add le_rfl small))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  by_cases g:(∑i,changes (X z i) (Y z i))≤(p:ℝ)*q
  · left
    change (e+4*A*q)/2≤|reduced ν t A (X z)-redMean ν n Q t A| at hz
    change e/2≤|reduced ν t A (Y z)-redMean ν n Q t A|
    linarith only [hz.trans ((abs_sub_le _ (reduced ν t A (Y z)) _).trans
      (add_le_add (edit tp ap ν g) le_rfl))]
  exact Or.inr (lt_of_not_ge g)

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 12. Price of the two crossings and the coverage comparison -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

variable [NeZero n] [NeZero p]
theorem moved (src:Source n Q l r) (lp:0<l) (lr:l≤r)
    (ap:0<A) (cp:0<C) (tp:0≤t)
    (exc:(sample P n).real {x|¬adaptive ν t A (cubic n p) x}≤C*cubic n p)
    (ref:(sample Q n).real {x|¬adaptive ν t A (cubic n p) x}≤C*cubic n p)
    (small:cubic n p≤q) (obs:Close n P Q q)
    (eu:(width l r A C+4*A)*q≤1):
    (sample P n).real (away ν n Q t ((width l r A C+4*A)*q))≤
      (4+16*factor l r A+C)*((width l r A C+4*A)*q):=by
  obtain ⟨U,pair,ob⟩:=obs
  have dp:=(cube_cost n p).2.2
  have qp:=dp.trans_le small
  obtain ⟨w1,w2,w3⟩:=width_ge l r ap cp
  have qe:=le_mul_of_one_le_left qp.le w1
  have upper:width l r A C*q≤(width l r A C+4*A)*q:=
    mul_le_mul_of_nonneg_right (by linarith) qp.le
  have slack: (4*A+C)*cubic n p≤(width l r A C+4*A)*q/2:=by
    have v:=mul_le_mul w2 small dp.le (zero_le_one.trans w1)
    linarith only [v,upper]
  apply (remove_guard ν ap dp.le exc ref slack).trans
  have rate:64*factor l r A*q^2≤(width l r A C*q)^2:=by
    rw [mul_pow];exact mul_le_mul_of_nonneg_right w3 (sq_nonneg _)
  have hi:=compare_red src lp lr ν tp ap (qp.trans_le qe) (upper.trans eu) qp qe rate
    ((cube_cost n p).1.trans (small.trans qe)) ob
  have ed:=edit_cross tp ap ν Q pair (width l r A C*q)
  rw [←add_mul] at ed
  have fp:=factor_pos l r ap
  have b:=mul_le_mul_of_nonneg_right (small.trans qe) cp.le
  have c:=mul_le_mul_of_nonneg_left upper (by positivity:0≤4+16*factor l r A+C)
  linarith only [ed,hi,b,c,qe]

omit [NeZero p] [NeZero n] in
theorem exc_prob (wt:matching ν B) (mn:0≤M) (kp:0<K) (ep:0<η):
    ∃A C:ℝ,0<A ∧ 0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p)
      (F:Mat p),dataClass P M κ K→
      (∀i j,(∑l,F i l*F j l)=correl P i j)→
      ∀t,curve F t∈Icc η (1-η)→
      (sample P n).real {x|¬adaptive ν t A (cubic n p) x}≤C*cubic n p:=by
  obtain ⟨A,C,ap,cp,b⟩:=uniform_adaptive (κ:=κ) wt mn kp ep
  refine ⟨A,C,ap,cp,?_⟩
  intro n p hn hp P F data fac t cent
  obtain ⟨E,_,pe,g⟩:=b n p P F data fac
  apply le_trans _ pe
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  exact Classical.byContradiction fun out=>hx (g x out t cent)

omit [NeZero p] [NeZero n] in
theorem fitted_concentration (wt:matching ν B) (mn:0≤M) (kp:0<K) (ep:0<η)
    (lp:0<l) (lr:l≤r):
    ∃W V:ℝ,1≤W ∧ 0<V ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p)
      (F:Mat p) (q:ℝ),dataClass P M κ K→dataClass Q M κ K→
      (∀i j,(∑k,F i k*F j k)=correl P i j)→(∀i j,(∑k,F i k*F j k)=correl Q i j)→
      Source n Q l r→cubic n p≤q→Close n P Q q→
      ∀t,curve F t∈Icc η (1-η)→W*q≤1→
        (sample P n).real (away ν n Q t (W*q))≤V*(W*q):=by
  obtain ⟨A,C,ap,cp,b⟩:=exc_prob (κ:=κ) wt mn kp ep
  have fp:=factor_pos l r ap
  refine ⟨width l r A C+4*A,4+16*factor l r A+C,by linarith [(width_ge l r ap cp).1],
    by positivity,?_⟩
  intro n p hn hp P Q F q data ref f g src small ob t ct eu
  exact moved src lp lr ap cp (radius_nonneg ep ct) (b n p P F data f t ct)
    (b n p Q F ref g t ct) small ob eu

omit [NeZero p] [NeZero n] in
theorem coverage_compare (wt:matching ν B) (mn:0≤M) (kp:0<K) (ep:0<η) (eh:η<1/2)
    (lp:0<l) (lr:l≤r) {J:ℝ} (cp:0<C) (jp:0<J):
    ∃T:ℝ,0<T ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p)
      (F:Mat p) (q:ℝ),dataClass P M κ K→dataClass Q M κ K→
      (∀i j,(∑k,F i k*F j k)=correl P i j)→(∀i j,(∑k,F i k*F j k)=correl Q i j)→
      Source n Q l r→cubic n p≤q→Close n P Q q→
      (∀t,curve F t∈Icc (η/2) (1-η/2)→|rectangleMass P n (cube t)-curve F t|≤C*q)→
      (∀t,curve F t∈Icc (η/2) (1-η/2)→|meanCDF ν n Q t-curve F t|≤J*q)→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤T*q:=by
  obtain ⟨W,V,w1,vp,b⟩:=fitted_concentration (κ:=κ) wt mn kp (half_pos ep) lp lr
  have wp:=zero_lt_one.trans_le w1
  refine ⟨(C+(J+1)+2*V+2*(J+1)/η)*W,by positivity,?_⟩
  intro n p hn hp P Q F q data ref f g src small ob pop bias
  have qp:=(cube_cost n p).2.2.trans_le small
  have qe:=le_mul_of_one_le_left qp.le w1
  rw [mul_assoc]
  exact Information.comparison P Q P F ep eh cp jp vp (mul_pos wp qp)
    (Leverage.marginals data).1 f
    (fun t ct=>(pop t ct).trans (mul_le_mul_of_nonneg_left qe cp.le))
    (fun t ct=>(bias t ct).trans (mul_le_mul_of_nonneg_left qe jp.le))
    (b n p P Q F q data ref f g src small ob)

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 13. The relaxed rate for a comparison Gaussian with matching covariance -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

theorem increase (d:dataClass P M κ K) (m:M≤a):dataClass P a κ K:=
  ⟨fun j=>⟨(d.1 j).1,(d.1 j).2.1,(d.1 j).2.2.1,(d.1 j).2.2.2.trans m⟩,d.2⟩

/-- P has the moments and the projected gap in the question. The additional
comparison restriction is Close to the Gaussian Q with the same covariance. -/
theorem gaussian_comparison (h:Parameters ν B η β M κ K b ρ) (z:Bool):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p) (F:Mat p) (q:ℝ),
      Data S M κ K b ρ n P→(z=true→RetainedJoin.third P)→
      Representation Q F→(∀i j,(∑k,F i k*F j k)=correl P i j)→
      Information.rate z n p≤q→cubic n p≤q→Close n P Q q→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*q:=by
  have ep:=h.eta_pos
  have hp:=half_pos ep
  have kp:=h.lower.trans_le h.ordered
  obtain ⟨C,S,cp,sp,pop⟩:=Information.population h z
  obtain ⟨J,T,jp,_,bias⟩:=q_gaussian_bias
    (gaussian_parameters h.weights hp (by linarith [h.eta_lt]) h.lower h.ordered)
  obtain ⟨V,vp,H⟩:=coverage_compare (κ:=κ) h.weights
    (show 0≤max M 3 by linarith [le_max_right M 3]) kp ep h.eta_lt h.lower h.ordered cp jp
  refine ⟨V,S,vp,sp,?_⟩
  intro n p hn hp P Q F q data third rep fac rate small close
  have gd:=Information.gaussian_input data fac rep h.lower T
  apply H n p P Q F q (increase (design data) (le_max_left ..)) (increase (design gd) (le_max_right ..))
    fac rep.gram (gaussian_source rep gd.spectrum) small close
  · exact fun t _=>(pop n p P F data fac third t).trans (mul_le_mul_of_nonneg_left rate cp.le)
  exact fun t ct=>(bias n p Q F gd rep t ct).trans
    (mul_le_mul_of_nonneg_left ((Information.rate_lower z n p).trans rate) jp.le)

theorem cube_rel (n p:ℕ) [NeZero n][NeZero p]:cubic n p≤4*relaxed n p:=by
  rw [Leverage.cubic_eq];exact Replica.budget n p

theorem Close.increase (h:Close n P Q q) (qp:0<q) (qe:q≤e):Close n P Q e:=by
  obtain ⟨U,⟨μ,mi,hx,hy,b⟩,ob⟩:=h
  refine ⟨U,⟨μ,mi,hx,hy,?_⟩,?_⟩
  · apply le_trans _ (b.trans qe)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro z hz
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left qe (Nat.cast_nonneg p)) hz
  rcases ob with ⟨d,dn,dom,s⟩|⟨d,kl,s⟩
  · exact Or.inl ⟨d,dn,fun E m=>(dom E m).trans (add_le_add le_rfl qe),
      s.trans (pow_le_pow_left₀ qp.le qe _)⟩
  exact Or.inr ⟨d,kl,s.trans (pow_le_pow_left₀ qp.le qe _)⟩

/-- Finite sample, with no dimension growth assumption. -/
theorem comparison_rate (h:Parameters ν B η β M κ K b ρ):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p) (F:Mat p) (q:ℝ),
      Data S M κ K b ρ n P→Representation Q F→(∀i j,(∑k,F i k*F j k)=correl P i j)→
      relaxed n p≤q→Close n P Q q→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*q:=by
  obtain ⟨C,S,cp,sp,t⟩:=gaussian_comparison h false
  refine ⟨C*4,S,by positivity,sp,?_⟩
  intro n p hn hp P Q F q data rep fac rate ob
  have qp:=(relaxed_pos n p).trans_le rate
  have qe:q≤4*q:=by linarith
  rw [mul_assoc]
  exact t n p P Q F _ data (by simp) rep fac (rate.trans qe)
    ((cube_rel n p).trans (by linarith)) (ob.increase qp qe)

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 14. Explicit dimension thresholds -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

variable [NeZero n] [NeZero p]
def noise (n p:ℕ):=√((1+log n)/p)

theorem noise_sq (n p:ℕ) [NeZero n][NeZero p]:(noise n p)^2=(1+log n)/p:=
  sq_sqrt (div_nonneg (add_nonneg zero_le_one (log_nonneg (by exact_mod_cast NeZero.pos n)))
    (Nat.cast_nonneg _))

theorem noise_le (dim:(n:ℝ)^2≤p*(ell p)^4*(1+log n)^9):noise n p≤target n p:=by
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have nn:0≤1+log n:=add_nonneg zero_le_one (log_nonneg (by exact_mod_cast NeZero.pos n))
  apply (sqrt_le_iff ..).mpr
  refine ⟨(target_pos n p).le,?_⟩
  rw [target,div_pow,div_le_div_iff₀ pp (by positivity)]
  exact (mul_le_mul_of_nonneg_left dim nn).trans_eq (by ring)

theorem square_size (dim:n^2≤p):(n:ℝ)^2≤p*(ell p)^4*(1+log n)^9:=by
  have a:1≤ell p:=le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos p))
  have b:1≤1+log n:=le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos n))
  rw [mul_assoc]
  exact (show (n:ℝ)^2≤p by exact_mod_cast dim).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ a) (one_le_pow₀ b)))

theorem self_noise (P:RowLaw p) (qp:0<q) (sm:noise n p≤q):Close n P P q:=by
  apply self_close P n qp
  rw [←noise_sq n p]
  exact pow_le_pow_left₀ (sqrt_nonneg _) sm _

def poly (B:ℝ):=1+4/Concentration.slope B
theorem poly_pos (B:ℝ):0<poly B:=by unfold poly Concentration.slope;positivity

theorem cubic_poly (B:ℝ) (lo:(p:ℝ)^(Concentration.slope B)<(n:ℝ)^3*2):
    cubic n p≤poly B*target n p:=by
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sp:0<Concentration.slope B:=by unfold Concentration.slope;positivity
  have lg:=log_lt_log (rpow_pos_of_pos pp (Concentration.slope B)) lo
  rw [log_rpow pp,log_mul (by positivity) (by positivity),log_pow] at lg
  norm_num at lg
  have nn:1≤1+log n:=le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos n))
  have b:log p≤4/Concentration.slope B*(1+log n):=by
    rw [div_mul_eq_mul_div,le_div_iff₀ sp]
    linarith only [lg,nn,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
  have ub:bandLog n p≤poly B*(1+log n):=by
    rw [bandLog,log_mul np.ne' pp.ne',poly]
    linarith only [b]
  have ll:1≤ell p:=le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos p))
  have ub':bandLog n p≤ell p*(1+log n):=by
    rw [bandLog,log_mul np.ne' pp.ne',ell]
    nlinarith only [mul_nonneg (log_nonneg (show 1≤(p:ℝ) by exact_mod_cast NeZero.pos p))
      (log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n))]
  have pl:=poly_pos B
  have bx:0≤bandLog n p:=zero_le_one.trans (Leverage.band_log n p).2
  rw [cubic,target,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ np.le
  rw [pow_succ]
  apply (mul_le_mul (pow_le_pow_left₀ bx ub' 2) ub bx (sq_nonneg _)).trans
  have m:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ nn (by decide:3≤5))
    (show 0≤poly B*(ell p)^2 by positivity)
  linarith only [m]

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 15. Dense Gaussian coverage for all sample sizes -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

theorem dense_gaussian (wt:matching ν B) (ep:0<η) (eu:η<1/2) (kp:0<κ) (ku:κ≤K):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (F:Mat p),
      Representation P F→standardRows P→spectralBounds P κ K→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*(target n p+noise n p):=by
  obtain ⟨C,S,cp,_,h⟩:=gaussian_comparison (gaussian_parameters wt ep eu kp ku) true
  obtain ⟨J,jp,t⟩:=Information.sparse_high wt ep eu kp ku (by norm_num:3≤(3:ℝ))
  have bp:=poly_pos B
  refine ⟨J+C*(1+poly B),by positivity,?_⟩
  intro n p hn hp P F rep std sp
  have gd:=gaussian_data rep std sp kp S n
  have tp:=target_pos n p
  have nn:0≤noise n p:=sqrt_nonneg _
  let q:=target n p+noise n p
  have qp:0<q:=by unfold q;positivity
  have tq:target n p≤q:=le_add_of_nonneg_right nn
  by_cases big:(n:ℝ)^3*2≤(p:ℝ)^(Concentration.slope B)
  · have pair:Information.Sparse P κ K 0:=⟨P,F,rep,std,sp,Information.coupled_self _⟩
    have b:=t n p P 0 std gd.fourth pair le_rfl (by simpa using big)
    exact b.trans (mul_le_mul (le_add_of_nonneg_right (by positivity)) tq tp.le (by positivity))
  have ub:=cubic_poly B (not_le.mp big)
  have step:q≤(1+poly B)*q:=le_mul_of_one_le_left qp.le (le_add_of_nonneg_right bp.le)
  have sm:cubic n p≤(1+poly B)*q:=ub.trans (mul_le_mul (by linarith) tq tp.le (by positivity))
  have ob:=self_noise P (qp.trans_le step) ((show noise n p≤q from le_add_of_nonneg_left tp.le).trans step)
  apply (h n p P P F _ gd (fun _=>reflected_third (gaussian_reflected rep))
    rep rep.gram (tq.trans step) sm ob).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left jp.le) qp.le

/-- The finite threshold is explicit and is sufficient, without any restriction from above. -/
theorem dense_second (wt:matching ν B) (ep:0<η) (eu:η<1/2) (kp:0<κ) (ku:κ≤K):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (F:Mat p),
      Representation P F→standardRows P→spectralBounds P κ K→
      (n:ℝ)^2≤p*(ell p)^4*(1+log n)^9→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*target n p:=by
  obtain ⟨C,cp,h⟩:=dense_gaussian wt ep eu kp ku
  refine ⟨C*2,by positivity,?_⟩
  intro n p hn hp P F rep std spec dim
  rw [mul_assoc,two_mul]
  exact (h n p P F rep std spec).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (noise_le dim)) cp.le)

theorem dense_square (wt:matching ν B) (ep:0<η) (eu:η<1/2) (kp:0<κ) (ku:κ≤K):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (F:Mat p),
      Representation P F→standardRows P→spectralBounds P κ K→n^2≤p→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*target n p:=by
  obtain ⟨C,cp,h⟩:=dense_second wt ep eu kp ku
  exact ⟨C,cp,fun n p _ _ P F rep std sp size=>h n p P F rep std sp (square_size size)⟩

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 16. General skewness with relative entropy or sparse perturbations -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

/-- The comparison can pass through a third, possibly different covariance law. -/
theorem close_near [NeZero p] (near:Information.Near P d m) (qp:0<q)
    (cost_d:(n*d+2)/p≤q^3) (cost_m:n*m≤p*q^2):
    ∃Q:RowLaw p,∃F:Mat p,Representation Q F ∧
      (∀i j,(∑k,F i k*F j k)=correl P i j) ∧ Close n P Q q:=by
  obtain ⟨U,Q,F,rep,fac,pair,kl⟩:=near
  exact ⟨Q,F,rep,fac,U,aligned_mean pair qp cost_m,Or.inr ⟨d,kl,cost_d⟩⟩

/-- Polynomial fourth moment. The edit and entropy budgets carry the first
power of p, regardless of the multiplier support bound B. -/
theorem entropy_second (h:Parameters ν B η β M κ K b ρ):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (d m:ℝ),
      Data S M κ K b ρ n P→Information.Near P d m→
      n*d+2≤p*(relaxed n p)^3→n*m≤p*(relaxed n p)^2→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*relaxed n p:=by
  obtain ⟨C,S,cp,sp,H⟩:=comparison_rate h
  refine ⟨C,S,cp,sp,?_⟩
  intro n p hn hp P d m data near dvd ev
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  obtain ⟨Q,F,rep,fac,cl⟩:=close_near near (relaxed_pos n p)
    ((div_le_iff₀ pp).mpr (by linarith only [dvd])) ev
  exact H n p P Q F _ data rep fac le_rfl cl

theorem entropy_only (h:Parameters ν B η β M κ K b ρ):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (d:ℝ),
      Data S M κ K b ρ n P→Information.GaussianEntropy P d→
      n*d+2≤p*(relaxed n p)^3→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*relaxed n p:=by
  obtain ⟨C,S,cp,sp,H⟩:=entropy_second h
  exact ⟨C,S,cp,sp,fun n p _ _ P d data ent dv=>H n p P d 0 data ent.near dv
    (by rw [mul_zero];positivity)⟩

theorem bounded_close [NeZero p] (pair:Bounded P Q m) (qp:0<q)
    (sm:noise n p≤q) [NeZero n] (cap:n*m≤p*q):Close n P Q q:=by
  refine ⟨Q,aligned_max pair qp.le cap,Or.inl ⟨0,le_rfl,?_,?_⟩⟩
  · intro E he;simpa using le_add_of_nonneg_right (a:=(sample Q n).real E) qp.le
  rw [loss,add_zero,←noise_sq n p]
  exact pow_le_pow_left₀ (sqrt_nonneg _) sm _

theorem bounded_second (h:Parameters ν B η β M κ K b ρ):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p)
      (F:Mat p) (m:ℝ),Data S M κ K b ρ n P→Representation Q F→
      (∀i j,(∑k,F i k*F j k)=correl P i j)→Bounded P Q m→
      (n:ℝ)^2≤p*(ell p)^4*(1+log n)^9→n*m≤p*relaxed n p→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*relaxed n p:=by
  obtain ⟨C,S,cp,sp,H⟩:=comparison_rate h
  refine ⟨C,S,cp,sp,?_⟩
  intro n p hn hp P Q F m data rep fac pair dim cost_m
  have r:target n p≤relaxed n p:=Information.rate_lower false n p
  exact H n p P Q F _ data rep fac le_rfl
    (bounded_close pair (relaxed_pos n p) ((noise_le dim).trans r) cost_m)

theorem small_likelihood (h:Parameters ν B η β M κ K b ρ):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p)
      (F:Mat p) (d:ℝ),Data S M κ K b ρ n P→Representation Q F→
      (∀i j,(∑k,F i k*F j k)=correl P i j)→0≤d→Dom n P Q d (relaxed n p)→
      1+log n+d≤p*(relaxed n p)^2→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*relaxed n p:=by
  obtain ⟨C,S,cp,sp,H⟩:=comparison_rate h
  refine ⟨C,S,cp,sp,?_⟩
  intro n p hn hp P Q F d data rep fac dn dom small
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  apply H n p P Q F _ data rep fac le_rfl
  exact ⟨P,self_aligned P n (relaxed_pos n p),Or.inl ⟨d,dn,dom,
    (div_le_iff₀ pp).mpr (by unfold loss;linarith only [small])⟩⟩

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 17. Changing the observed maximum under a coupling -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}
open OrdinaryWildThreeHalves (lowerEnvelope envelopeTailConstant scalar_envelope_sum
  centralOffset centralOffset_nonneg centralDimension centralDimension_one
  central_above_envelope envelope_mills_budget scalarTailPrice)
open OrdinaryWildThreeHalves.Move (central_abs)

theorem Bounded.mean (pair:Bounded P Q m):Coupled P Q m:=by
  obtain ⟨μ,mi,hx,hy,b⟩:=pair
  refine ⟨μ,mi,hx,hy,?_⟩
  have v:Integrable (fun z:Vec p×Vec p=>changes z.1 z.2) μ:=
    (integrable_const (p:ℝ)).mono' changes_m.aestronglyMeasurable (ae_of_all μ fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Information.changes_bound ..).1]
      exact (Information.changes_bound ..).2)
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono_ae v (integrable_const m) b

variable [NeZero n][NeZero p]

theorem raw_edit (std:standardRows P) (mom:momentBound P 4 M)
    (stq:standardRows Q) (moq:momentBound Q 4 M) (pair:Coupled P Q m)
    (mn:0≤M) (bn:0≤b) (mv:0≤m) (big:4≤n) (tiny:cubic n p≤1)
    (tv:√((lowerEnvelope p b)^2+2)≤t) (lim:n*m*bandLog n p≤p*q):
    |rectangleMass P n (cube t)-rectangleMass Q n (cube t)|≤envelopeTailConstant M b*q:=by
  let u:=lowerEnvelope p b
  have up:= (envelope_mills_budget p bn).1.le
  have tp:0≤t:=(sqrt_nonneg _).trans tv
  have below:u^2+1≤t^2:=by
    have h:=pow_le_pow_left₀ (sqrt_nonneg _) tv 2
    rw [sq_sqrt (by positivity)] at h
    unfold u;linarith
  have ru:OrdinaryWildThreeHalves.rate n p≤1:=by
    rw [Leverage.cubic_eq] at tiny
    nlinarith [sq_nonneg (OrdinaryWildThreeHalves.rate n p-1)]
  apply (Information.box_difference std mom stq moq pair (by omega:2≤n) up tp below).trans
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have c:=mul_le_mul_of_nonneg_left
    (scalar_envelope_sum (n:=n) (p:=p) (m:=n-1) mn bn big (by omega) ru)
      (show 0≤(n:ℝ)*m by positivity)
  rw [←(Leverage.band_log n p).1] at c
  have en:0≤envelopeTailConstant M b:=by unfold envelopeTailConstant;positivity
  apply le_of_mul_le_mul_left _ pp
  linarith only [c,mul_le_mul_of_nonneg_left lim en]

omit [NeZero n] [NeZero p] in
theorem exc_at {v:ℝ} (tv:t≤v)
    (exc:(sample P n).real {x|¬adaptive ν t A (cubic n p) x}≤C*cubic n p):
    (sample P n).real {x|¬adaptive ν v A (cubic n p) x}≤C*cubic n p:=by
  apply le_trans _ exc
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x no yes
  apply no
  intro J
  apply le_trans _ (yes J)
  exact Finset.sum_le_sum fun j _=>measureReal_mono (fun w hw=>tv.trans hw)

omit [NeZero n] in
theorem unit (P:RowLaw p) (ν:ProbabilityMeasure ℝ) (ep:0<η) (eu:η<1/2):
    uniformError P (wildSingle (n:=n) ν .absolute) η≤1:=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  apply (uniform_iff ep eu P).mpr
  intro a ha
  exact ScaleMix.unit_dist (show coverage P (wildSingle (n:=n) ν .absolute) a∈Icc (0:ℝ) 1
        from ⟨measureReal_nonneg,measureReal_le_one⟩)
      ⟨ep.le.trans ha.1,ha.2.trans (by linarith)⟩

theorem lower_range (c:ℝ) (cp:1≤c) (sm:cubic n p≤q) (noise_small:noise n p≤q)
    (tiny:(4+c)*q<1):4≤n ∧ c≤(p:ℝ) ∧ cubic n p≤1:=by
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:=(cube_cost n p).2.2
  have qp:=dp.trans_le sm
  have nn:1/(n:ℝ)≤q:=(cube_cost n p).1.trans sm
  have p1:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have pn:1/(p:ℝ)≤q:=by
    apply le_trans _ noise_small
    apply le_sqrt_of_sq_le
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) pp]
    have f:=log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n)
    nlinarith only [p1,mul_nonneg f (sq_nonneg (p:ℝ))]
  have zp:0<4+c:=by linarith
  have l:=(mul_le_mul_of_nonneg_left nn zp.le).trans_lt tiny
  have r:=(mul_le_mul_of_nonneg_left pn zp.le).trans_lt tiny
  rw [←mul_div_assoc,div_lt_one np] at l
  rw [←mul_div_assoc,div_lt_one pp] at r
  exact ⟨by exact_mod_cast (show 4≤(n:ℝ) by linarith),by linarith,
    sm.trans ((le_mul_of_one_le_left qp.le (show 1≤4+c by linarith)).trans tiny.le)⟩

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 18. Separate covariance matrices for the two laws -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}
open OrdinaryWildThreeHalves (lowerEnvelope envelopeTailConstant scalar_envelope_sum
  centralOffset centralOffset_nonneg centralDimension centralDimension_one
  central_above_envelope envelope_mills_budget scalarTailPrice)
open OrdinaryWildThreeHalves.Move (central_abs)

/-- No gap or symmetry hypothesis on P and no matching of the two covariance matrices.
The spectral lower and upper bounds are required for Q only. -/
theorem unmatched (wt:matching ν B) (ep:0<η) (eu:η<1/2) (kp:0<κ) (ku:κ≤K) (mp:3≤M):
    ∃T:ℝ,0<T ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p) (F:Mat p) (l r m q:ℝ),
      dataClass P M l r→Representation Q F→standardRows Q→spectralBounds Q κ K→
      0≤m→Coupled P Q m→n*m*bandLog n p≤p*q→
      target n p≤q→cubic n p≤q→noise n p≤q→Close n P Q q→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤T*q:=by
  have hp:=half_pos ep
  have eh:=half_pos hp
  have mu:0≤M:=by linarith
  let b:=centralOffset K (η/2/2)
  let c:=centralDimension K (η/2/2)
  have bn:0≤b:=centralOffset_nonneg ..
  have c1:1≤c:=centralDimension_one ..
  have cn:=zero_lt_one.trans_le c1
  obtain ⟨C,S,cp,_,pop⟩:=Information.population (gaussian_parameters wt ep eu kp ku) true
  obtain ⟨J,T,jp,_,bias⟩:=q_gaussian_bias (gaussian_parameters wt hp (by linarith) kp ku)
  obtain ⟨A,D,ap,dp,tail⟩:=Leverage.envelope wt mu bn
  let W:=width κ K A D+4*A
  have w1:1≤W:=(width_ge κ K ap dp).1.trans (le_add_of_nonneg_right (by positivity))
  have wp:=zero_lt_one.trans_le w1
  let V:=4+16*factor κ K A+D
  have fp:=factor_pos κ K ap
  have vp:0<V:=by unfold V;positivity
  let G:=envelopeTailConstant M b+C
  have gp:0<G:=by unfold G envelopeTailConstant;positivity
  let U:=G+(J+1)+2*V+2*(J+1)/η
  have up:0<U:=by unfold U;positivity
  refine ⟨(4+c)+U*W,by positivity,?_⟩
  intro n p hn hpp P Q F l r m q data rep std sp mn pair lim rt sm noise_small close
  have qp:=(target_pos n p).trans_le rt
  by_cases large:1≤(4+c)*q
  · apply (unit P ν ep eu).trans
    exact large.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) qp.le)
  obtain ⟨big,dim,tiny⟩:=lower_range c c1 sm noise_small (lt_of_not_ge large)
  have g:=gaussian_data rep std sp kp S n
  have fq:=increase (design g) mp
  have qe:=le_mul_of_one_le_left qp.le w1
  have floor (t:ℝ) (ct:curve F t∈Icc (η/2) (1-η/2)):√((lowerEnvelope p b)^2+2)≤t:=
    central_above_envelope Q F fq rep.gram (kp.trans_le ku) eh (central_abs F hp ct).1 dim
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity:0≤4+c) (a:=U*W)) qp.le)
  rw [mul_assoc]
  apply Information.comparison P Q Q F ep eu gp jp vp (mul_pos wp qp) std rep.gram
  · intro t ct
    have x:=raw_edit (Leverage.marginals data).1 (Leverage.marginals data).2 std
      (Leverage.marginals fq).2 pair mu bn mn big tiny (floor t ct) lim
    have y:|rectangleMass Q n (cube t)-curve F t|≤C*target n p:=
      pop n p Q F g rep.gram (fun _=>reflected_third (gaussian_reflected rep)) t
    apply (abs_sub_le _ (rectangleMass Q n (cube t)) _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left qe gp.le)
    rw [show G=envelopeTailConstant M b+C from rfl,add_mul]
    exact add_le_add x (y.trans (mul_le_mul_of_nonneg_left rt cp.le))
  · exact fun t ct=>(bias n p Q F (gaussian_data rep std sp kp T n) rep t ct).trans
      (mul_le_mul_of_nonneg_left (rt.trans qe) jp.le)
  intro t ct we
  have tv:lowerEnvelope p b≤t:=(le_sqrt_of_sq_le (show (lowerEnvelope p b)^2≤
    (lowerEnvelope p b)^2+2 by linarith)).trans (floor t ct)
  exact moved (gaussian_source rep sp) kp ku ap dp (radius_nonneg hp ct)
    (exc_at tv (tail n p P l r data)) (exc_at tv (tail n p Q κ K fq)) sm close we

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 19. Removing spectral and characteristic function conditions on the edited law -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

theorem only_moments (std:standardRows P) (mo:momentBound P 4 M):
    dataClass P M 0 p:=by
  have second (j : Fin p) : (∫ x, (x j)^2 ∂(P : Measure (Vec p))) = 1 := by
    simp_rw [sq]; exact (std j).2
  have i2 (j : Fin p) : Integrable (fun x => (x j)^2) (P : Measure (Vec p)) := by
    by_contra bad
    have v := second j
    rw [integral_undef bad] at v
    norm_num at v
  constructor
  · intro j
    have power (z : ℝ) : |z|^(4:ℝ) = z^(4:ℕ) := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      exact Even.pow_abs (by decide) z
    exact ⟨(std j).1,second j,by simpa only [power] using mo j⟩
  intro z
  dsimp only
  rw [zero_mul]
  refine ⟨integral_nonneg fun _=>sq_nonneg _,?_⟩
  have ub (x:Vec p):(∑j,z j*x j)^2≤(∑j,(z j)^2)*(∑j,(x j)^2):=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z x
  have i:Integrable (fun x=>∑j,(x j)^2) (P:Measure (Vec p)):=integrable_finset_sum _ fun j _=>i2 j
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _=>sq_nonneg _))
    (i.const_mul (∑j,z j^2)) (ae_of_all _ ub)).trans
  rw [integral_const_mul,integral_finset_sum _ (fun j _=>i2 j)]
  simp [second,mul_comm]

theorem sparse_moments (wt:matching ν B) (ep:0<η) (eu:η<1/2) (kp:0<κ) (ku:κ≤K) (mp:3≤M):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p) (F:Mat p) (m q:ℝ),
      standardRows P→momentBound P 4 M→Representation Q F→standardRows Q→spectralBounds Q κ K→
      0≤m→Bounded P Q m→n*m*bandLog n p≤p*q→target n p≤q→cubic n p≤q→noise n p≤q→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*q:=by
  obtain ⟨C,cp,H⟩:=unmatched wt ep eu kp ku mp
  refine ⟨C,cp,?_⟩
  intro n p hn hp P Q F m q std mo rep sq sp mn pair edit rt sm no
  have qp:=(target_pos n p).trans_le rt
  exact H n p P Q F 0 p m q (only_moments std mo) rep sq sp mn pair.mean edit rt sm no
    (bounded_close pair qp no ((le_mul_of_one_le_right (by positivity)
      (Leverage.band_log n p).2).trans edit))

theorem sparse_second (wt:matching ν B) (ep:0<η) (eu:η<1/2) (kp:0<κ) (ku:κ≤K) (mp:3≤M):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p) (F:Mat p) (m:ℝ),
      standardRows P→momentBound P 4 M→Representation Q F→standardRows Q→spectralBounds Q κ K→
      0≤m→Bounded P Q m→n*m*bandLog n p≤p*relaxed n p→
      (n:ℝ)^2≤p*(ell p)^4*(1+log n)^9→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*relaxed n p:=by
  obtain ⟨C,cp,H⟩:=sparse_moments wt ep eu kp ku mp
  refine ⟨C*4,by positivity,?_⟩
  intro n p hn hp P Q F m std mo rep sq sp mn pair edit dim
  have grow:relaxed n p≤4*relaxed n p:=by linarith [relaxed_pos n p]
  have rt:target n p≤4*relaxed n p:=(show target n p≤relaxed n p
    from Information.rate_lower false n p).trans grow
  rw [mul_assoc]
  exact H n p P Q F m _ std mo rep sq sp mn pair
    (edit.trans (mul_le_mul_of_nonneg_left grow (Nat.cast_nonneg p))) rt
    (cube_rel n p) ((noise_le dim).trans rt)

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 20. Nonlinear transformations of a correlated Gaussian -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

/-- The source restriction applies to the sample. Coordinatewise
transforms of a correlated Gaussian row give one special case. -/
theorem source_rate (lp:0<l) (lr:l≤r) (h:Parameters ν B η β M κ K b ρ):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p),
      Data S M κ K b ρ n P→Source n P l r→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*(√(relaxed n p)+noise n p):=by
  have ep:=h.eta_pos
  have kp:=h.lower.trans_le h.ordered
  obtain ⟨C,S,cp,sp,pop⟩ := deterministic_cube h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨J,T,jp,_,mse⟩ := actual_mse h
  obtain ⟨V,vp,compare⟩:=coverage_compare (κ:=κ) h.weights h.moment kp ep h.eta_lt
    lp lr cp (sqrt_pos.mpr jp)
  refine ⟨1+V*4,max S T,by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P data src
  obtain ⟨F,fac⟩:=Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
  let e:=√(relaxed n p)+noise n p
  have rp:=relaxed_pos n p
  have nn:0≤noise n p:=sqrt_nonneg _
  have ep':0<e:=by unfold e;positivity
  by_cases small:relaxed n p≤1
  · have st:relaxed n p≤√(relaxed n p):=by apply le_sqrt_of_sq_le;nlinarith only [rp,small]
    have lq:√(relaxed n p)≤e:=le_add_of_nonneg_right nn
    have qe:e≤4*e:=by linarith
    have big:relaxed n p≤e:=st.trans lq
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by norm_num:0≤(1:ℝ)) (a:=V*4)) ep'.le)
    rw [mul_assoc]
    apply compare n p P P F _ (design data) (design data) fac fac src
      ((cube_rel n p).trans (mul_le_mul_of_nonneg_left big (by norm_num)))
      (self_noise P (ep'.trans_le qe) ((show noise n p≤e from le_add_of_nonneg_left (sqrt_nonneg _)).trans qe))
    · exact fun t _=>(pop n p P F (data.restrict (le_max_left ..)) fac t).trans
        (mul_le_mul_of_nonneg_left (big.trans qe) cp.le)
    intro t ct
    letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
    have u := mse n p P F (data.restrict (le_max_right ..)) fac t ct
    rw [centering_identity] at u
    have z : 0 ≤ ∫x,errSq ν t (meanCDF ν n P t) x ∂sample P n :=
      integral_nonneg (fun x => sq_nonneg _)
    have sm : (meanCDF ν n P t - curve F t)^2 ≤ J*relaxed n p :=
      (le_add_of_nonneg_left z).trans u
    apply le_trans _ (mul_le_mul_of_nonneg_left (lq.trans qe) (sqrt_nonneg J))
    rw [←sqrt_mul jp.le,←sqrt_sq_eq_abs]
    exact sqrt_le_sqrt sm
  have one:1≤e:=(Real.one_le_sqrt.mpr (le_of_not_ge small)).trans
    (le_add_of_nonneg_right nn)
  exact (unit P ν ep h.eta_lt).trans (one_le_mul_of_one_le_of_one_le (by linarith) one)

theorem transformed (lp:0<l) (lr:l≤r) (h:Parameters ν B η β M κ K b ρ):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p),
      Data S M κ K b ρ n P→Latent P l r→n≤p→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*√(relaxed n p):=by
  obtain ⟨C,S,cp,sp,H⟩:=source_rate lp lr h
  refine ⟨C*2,S,by positivity,sp,?_⟩
  intro n p hn hp P data gen size
  obtain ⟨U,F,G,rep,sp,_,_,row⟩:=gen
  have h1:1≤1+log n:=le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos n))
  have p1:1≤ell p:=le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos p))
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have grow:1+log n≤(ell p)^2*(1+log n)^5:=
    (le_self_pow₀ h1 (by decide:(5:ℕ)≠0)).trans (le_mul_of_one_le_left
      (pow_nonneg (zero_le_one.trans h1) _) (one_le_pow₀ p1))
  have b:noise n p≤√(relaxed n p):=by
    apply sqrt_le_sqrt
    apply le_trans _ (show target n p≤relaxed n p from Information.rate_lower false n p)
    exact (div_le_div_of_nonneg_left (zero_le_one.trans h1) np
      (Nat.cast_le.mpr size)).trans (div_le_div_of_nonneg_right grow np.le)
  rw [mul_assoc,two_mul]
  exact (H n p P data (source_map rep sp G row)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl b) cp.le)

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 21. Necessary and sufficient signed centering estimates -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

variable {F:Mat p}
theorem reverse_prob [NeZero n] [NeZero p] {C J L e:ℝ}
    (ep:0<η) (eu:η<1/2) (cp:0<C) (jp:0<J) (lp:0<L) (en:0<e)
    (central:curve F t ∈ Icc (2*η) (1-2*η))
    (pop:|rectangleMass P n (cube t)-curve F t|≤C*e)
    (v:e≤1→(sample P n).real (away ν n P t e)≤L*e)
    (cov:uniformError P (wildSingle (n:=n) ν .absolute) η ≤ J*e) :
    |meanCDF ν n P t-curve F t| ≤ (C+J+L+2+(C+J+L+1)/η)*e := by
  let d:=(C+J+L+1)*e
  have dp:0<d:=by unfold d;positivity
  by_cases small:d≤η
  · have pl:curve F t-d∈Icc η (1-η) := ⟨by linarith [central.1],by linarith [central.2]⟩
    have pu:curve F t+d∈Icc η (1-η) := ⟨by linarith [central.1],by linarith [central.2]⟩
    have q:=v (by unfold d at small;linarith only [small,eu,mul_pos cp en,mul_pos jp en,mul_pos lp en])
    have a:= (paired_comparison ep eu pl q cov).1
    have b:= (paired_comparison ep eu pu q cov).2
    have low:curve F t-d-e < meanCDF ν n P t := by
      by_contra! bad
      have j:=a bad
      unfold d at j
      linarith only [j,en,(abs_le.mp pop).1]
    have high:meanCDF ν n P t < curve F t+d+e := by
      by_contra! bad
      have j:=b bad
      unfold d at j
      linarith only [j,en,(abs_le.mp pop).2]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (show 0≤(C+J+L+1)/η by positivity)) en.le)
    unfold d at low high
    exact abs_le.mpr ⟨by linarith only [low],by linarith only [high]⟩
  · have q:1≤(C+J+L+1)/η*e:=by
      rw [div_mul_eq_mul_div,le_div_iff₀ ep,one_mul]
      exact (le_of_not_ge small)
    exact (mean_unit F P ν n t).trans (q.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) en.le))


theorem bias_necessary (lp:0<l) (lr:l≤r) {J:ℝ} (jp:0<J) (h:Parameters ν B η β M κ K b ρ):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (F:Mat p) (e:ℝ),
      Data S M κ K b ρ n P→(∀i j,(∑k,F i k*F j k)=correl P i j)→Source n P l r→
      relaxed n p≤e→noise n p≤e→uniformError P (wildSingle (n:=n) ν .absolute) η≤J*e→
      ∀t,curve F t∈Icc (2*η) (1-2*η)→|meanCDF ν n P t-rawMean ν P n t|≤C*e:=by
  have ep:=h.eta_pos
  have kp:=h.lower.trans_le h.ordered
  obtain ⟨C,S,cp,sp,pop⟩ := deterministic_cube h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨H,T,jh,_,raw⟩ := before_centering h
  obtain ⟨W,V,w1,vp,conc⟩:=fitted_concentration (κ:=κ) h.weights h.moment kp
    (show 0<2*η by positivity) lp lr
  have wp:=zero_lt_one.trans_le w1
  let K':=C+J+V+2+(C+J+V+1)/η
  refine ⟨K'*(W*4)+H,max S T,by unfold K';positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P F e data fac src re no cov t ct
  have en:=(relaxed_pos n p).trans_le re
  have qe:e≤4*e:=by linarith
  have we:=le_mul_of_one_le_left (en.trans_le qe).le w1
  have ev:=qe.trans we
  have sm:=(cube_rel n p).trans (mul_le_mul_of_nonneg_left re (by norm_num:0≤(4:ℝ)))
  have cl:=self_noise P (en.trans_le qe) (no.trans qe)
  have v:=conc n p P P F (4*e) (design data) (design data) fac fac src sm cl t ct
  have a:=(pop n p P F (data.restrict (le_max_left ..)) fac t).trans
    (mul_le_mul_of_nonneg_left (re.trans ev) cp.le)
  have w:=reverse_prob ep h.eta_lt cp jp vp (en.trans_le ev) ct a v
    (cov.trans (mul_le_mul_of_nonneg_left ev jp.le))
  have z:= (raw n p P F (data.restrict (le_max_right ..)) fac t).1.trans
    (mul_le_mul_of_nonneg_left re jh.le)
  apply (abs_sub_le _ (curve F t) _).trans
  rw [add_mul,abs_sub_comm (curve F t),mul_assoc K',mul_assoc W]
  exact add_le_add w z

theorem bias_sufficient (lp:0<l) (lr:l≤r) {J:ℝ} (jp:0<J) (h:Parameters ν B η β M κ K b ρ):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (F:Mat p) (e:ℝ),
      Data S M κ K b ρ n P→(∀i j,(∑k,F i k*F j k)=correl P i j)→Source n P l r→
      relaxed n p≤e→noise n p≤e→
      (∀t,curve F t∈Icc (η/2) (1-η/2)→|meanCDF ν n P t-rawMean ν P n t|≤J*e)→
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*e:=by
  have ep:=h.eta_pos
  have kp:=h.lower.trans_le h.ordered
  obtain ⟨C,S,cp,sp,pop⟩ := deterministic_cube h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨H,T,jh,_,raw⟩ := before_centering h
  obtain ⟨V,vp,comp⟩:=coverage_compare (κ:=κ) h.weights h.moment kp ep h.eta_lt
    lp lr cp (add_pos jp jh)
  refine ⟨V*4,max S T,by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P F e data fac src re no shift
  have en:=(relaxed_pos n p).trans_le re
  have qe:e≤4*e:=by linarith
  have sm:=(cube_rel n p).trans (mul_le_mul_of_nonneg_left re (by norm_num:0≤(4:ℝ)))
  rw [mul_assoc]
  apply comp n p P P F _ (design data) (design data) fac fac src sm
    (self_noise P (en.trans_le qe) (no.trans qe))
  · exact fun t _=>(pop n p P F (data.restrict (le_max_left ..)) fac t).trans
      (mul_le_mul_of_nonneg_left (re.trans qe) cp.le)
  intro t ct
  apply (abs_sub_le _ (rawMean ν P n t) _).trans
  have z:= (raw n p P F (data.restrict (le_max_right ..)) fac t).1.trans
    (mul_le_mul_of_nonneg_left re jh.le)
  rw [add_mul]
  exact add_le_add ((shift t ct).trans (mul_le_mul_of_nonneg_left qe jp.le))
    (z.trans (mul_le_mul_of_nonneg_left qe jh.le))

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 22. Continuity from below on arbitrary sets of real radii -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

/-- A subset of the real line need not have the order topology.
Only open upper rays and separability are needed here. -/
theorem cg {α:Type*} [Nonempty α] [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
    [TopologicalSpace.SeparableSpace α] : (atTop:Filter α).IsCountablyGenerated:=by
  by_cases h:∃x:α, IsTop x
  · obtain ⟨x,hx⟩:=h
    rw [atTop_eq_pure_of_isTop hx]
    exact isCountablyGenerated_pure x
  let d:=TopologicalSpace.denseSeq α
  have dr:DenseRange d:=TopologicalSpace.denseRange_denseSeq α
  have v:(atTop:Filter α)=generate (Ici '' range d):=by
    apply atTop_eq_generate_of_not_bddAbove
    rintro ⟨x,hx⟩
    simp only [IsTop,not_exists,not_forall,not_le] at h
    obtain ⟨y,hy⟩:=h x
    obtain ⟨i,hi⟩:=dr.exists_mem_open isOpen_Ioi (show (Ioi x).Nonempty from ⟨y,hy⟩)
    exact (not_lt.mpr (hx (mem_range_self i))) hi
  rw [v]
  exact ⟨_,(countable_range _).image _,rfl⟩

variable {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
theorem chance {S:Set ℝ} {E:S→Set X} {δ:ℝ} (dn:0≤δ) (b:∀t,μ.real (E t)≤δ)
    (dir:Monotone E ∨ Antitone E):
    μ.real (⋃t,E t)≤δ:=by
  rcases isEmpty_or_nonempty S with h|h
  · simpa using dn
  letI:(atTop:Filter S).IsCountablyGenerated:=cg
  letI:(atBot:Filter S).IsCountablyGenerated:=cg (α:=Sᵒᵈ)
  have q:μ (⋃t,E t)=⨆t,μ (E t):=by
    rcases dir with h|h
    · exact h.measure_iUnion
    exact h.measure_iUnion
  rw [measureReal_def,q]
  apply ENNReal.toReal_le_of_le_ofReal dn
  apply iSup_le
  intro t
  have v:=ENNReal.ofReal_le_ofReal (b t)
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at v

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 23. Passing from individual radii to a simultaneous band -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

variable {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]

/-- For the exceptional set E the price is paid only once. The radius set
can even depend on the underlying population law. -/
theorem grid [NeZero n] (f:ℝ→X→ℝ) (mono:∀x,Monotone fun t=>f t x)
    (m:ℝ→ℝ) (mr:∀t,m t∈Icc (0:ℝ) 1) (S:Set ℝ) (E:Set X) {e δ:ℝ} (dn:0≤δ)
    (pt:∀t∈S,μ.real {x|x∉E ∧ e≤|f t x-m t|}≤δ):
    ∃F:Set X,MeasurableSet F ∧ μ.real F≤μ.real E+((n:ℝ)+1)*(2*δ) ∧
      ∀x,x∉F→∀t∈S,|f t x-m t|≤e+1/(n:ℝ):=by
  classical
  let c:=fun i:Fin (n+1)=>(i.val:ℝ)
  let W:=fun i:Fin (n+1)=>{t:ℝ| t∈S ∧ c i≤n*m t ∧ n*m t≤c i+1}
  let U:=fun i:Fin (n+1)=>fun t:W i=>{x|x∉E ∧ c i+1+n*e≤n*f t x}
  let V:=fun i:Fin (n+1)=>fun t:W i=>{x|x∉E ∧ n*f t x+n*e≤c i}
  let R:=fun i:Fin (n+1)=>(⋃t,U i t) ∪ (⋃t,V i t)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have up (i) (t:W i):μ.real (U i t)≤δ:=by
    apply le_trans _ (pt t t.2.1)
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro x ⟨hx,high⟩
    refine ⟨hx,le_trans ?_ (le_abs_self _)⟩
    apply le_of_mul_le_mul_left _ np
    linarith only [high,t.2.2.2]
  have lo (i) (t:W i):μ.real (V i t)≤δ:=by
    apply le_trans _ (pt t t.2.1)
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro x ⟨hx,low⟩
    refine ⟨hx,le_trans ?_ (le_abs_self (m t-f t x) |>.trans_eq (abs_sub_comm ..))⟩
    apply le_of_mul_le_mul_left _ np
    linarith only [low,t.2.2.1]
  have bd (i):μ.real (R i)≤2*δ:=by
    have u:Monotone (U i):=by
      intro t v h x hx
      exact ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_left (mono x h) np.le)⟩
    have v:Antitone (V i):=by
      intro t v h x hx
      exact ⟨hx.1,(add_le_add (mul_le_mul_of_nonneg_left (mono x h) np.le) le_rfl).trans hx.2⟩
    rw [two_mul]
    exact (measureReal_union_le ..).trans (add_le_add (chance dn (up i) (Or.inl u))
      (chance dn (lo i) (Or.inr v)))
  let D:=E∪⋃i,R i
  refine ⟨toMeasurable μ D,measurableSet_toMeasurable ..,?_,?_⟩
  · rw [measureReal_def,measure_toMeasurable]
    apply (measureReal_union_le ..).trans
    apply add_le_add le_rfl
    apply (measureReal_iUnion_fintype_le _).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one] using (Finset.sum_le_sum (s:=Finset.univ) fun i _=>bd i)
  intro x hx t ht
  have ok:x∉D:=fun a=>hx (subset_toMeasurable μ D a)
  have ex:x∉E:=fun a=>ok (Or.inl a)
  have mm:=mul_le_of_le_one_right np.le (mr t).2
  let i:Fin (n+1):=⟨⌊(n:ℝ)*m t⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le mm)⟩
  have z:t∈W i:=⟨ht,Nat.floor_le (mul_nonneg np.le (mr t).1),(Nat.lt_floor_add_one _).le⟩
  have bad:x∉R i:=fun a=>ok (Or.inr (mem_iUnion.mpr ⟨i,a⟩))
  have u:(n:ℝ)*f t x<c i+1+n*e:=lt_of_not_ge fun h=>
    bad (Or.inl (mem_iUnion.mpr ⟨⟨t,z⟩,ex,h⟩))
  have v:c i<n*f t x+n*e:=lt_of_not_ge fun h=>
    bad (Or.inr (mem_iUnion.mpr ⟨⟨t,z⟩,ex,h⟩))
  apply le_of_mul_le_mul_left _ np
  rw [←abs_of_pos np,←abs_mul,abs_of_pos np,mul_add,mul_one_div,div_self np.ne']
  exact abs_le.mpr ⟨by linarith only [v,z.2.2],by linarith only [u,z.2.1]⟩

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 24. One exceptional set for every central radius -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

variable [NeZero n] [NeZero p]
omit [NeZero n] in
theorem mean_mem (Q:RowLaw p) (ν:ProbabilityMeasure ℝ) (n:ℕ) (t:ℝ):
    meanCDF ν n Q t∈Icc (0:ℝ) 1:=by
  letI:IsProbabilityMeasure (sample Q n):=Measure.pi.instIsProbabilityMeasure _
  refine ⟨integral_nonneg fun x=>(wildCDF_mem ν t x).1,?_⟩
  apply (integral_mono (good_int (sample Q n) (wildCDF_measurable ν t) (wildCDF_mem ν t))
    (integrable_const (1:ℝ)) (fun x=>(wildCDF_mem ν t x).2)).trans_eq
  rw [integral_const,measureReal_univ_eq_one,one_smul]

omit [NeZero n] in
theorem mean_mono (Q:RowLaw p) (ν:ProbabilityMeasure ℝ) (n:ℕ):
    Monotone (meanCDF ν n Q):=by
  letI:IsProbabilityMeasure (sample Q n):=Measure.pi.instIsProbabilityMeasure _
  intro t v tv
  exact integral_mono (good_int (sample Q n) (wildCDF_measurable ν t) (wildCDF_mem ν t))
    (good_int (sample Q n) (wildCDF_measurable ν v) (wildCDF_mem ν v)) (fun x=>wildCDF_mono ν x tv)

omit [NeZero p] in
theorem grid_mass (n:ℕ) [NeZero n] (dn:0≤d):
    exp d*(((n:ℝ)+1)*(2*(2*exp (-3*loss n d))))≤8/(n:ℝ):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have no:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have a:exp d*exp (-3*loss n d)≤1/(n:ℝ)^2:=by
    rw [←exp_add,one_div,←exp_log (sq_pos_of_pos np),←exp_neg,log_pow]
    apply exp_le_exp.mpr
    unfold loss
    norm_num
    linarith only [dn,log_nonneg no]
  have b:=mul_le_mul a (show (n:ℝ)+1≤2*n by linarith) (by positivity) (by positivity)
  apply le_trans (b:=4*(1/(n:ℝ)^2*(2*n)))
  · linarith only [b]
  exact le_of_eq (by field_simp;ring)

theorem trimmed_grid {δ:ℝ} (src:Source n Q l r) (lp:0<l) (lr:l≤r) (ap:0<A) (cp:0<C)
    (dn:0≤d) (dom:Dom n P Q d δ) (sm:cubic n p≤q) (dim:loss n d/p≤q^2)
    (S:Set ℝ) (E:Set (Rows n p))
    (ok:∀x,x∉E→∀t∈S,adaptive ν t A (cubic n p) x)
    (tp:∀t∈S,0≤t)
    (ref:∀t∈S,(sample Q n).real {x|¬adaptive ν t A (cubic n p) x}≤C*cubic n p)
    (eu:width l r A C*q≤1):
    ∃D:Set (Rows n p),MeasurableSet D ∧ (sample P n).real D≤8/(n:ℝ)+δ ∧
      ∀x,x∉E→x∉D→∀t∈S,|wildCDF ν t x-meanCDF ν n Q t|≤width l r A C*q+1/(n:ℝ):=by
  classical
  letI:IsProbabilityMeasure (sample Q n):=Measure.pi.instIsProbabilityMeasure _
  let f:=fun t:ℝ=>fun x:Rows n p=>if x∈E then meanCDF ν n Q t else wildCDF ν t x
  have mono (x:Rows n p):Monotone (fun t=>f t x):=by
    by_cases hx:x∈E
    · simpa only [f,if_pos hx] using mean_mono Q ν n
    simpa only [f,if_neg hx] using wildCDF_mono ν x
  let W:=width l r A C
  have dp:=(cube_cost n p).2.2
  have qp:=dp.trans_le sm
  obtain ⟨w1,w2,w3⟩:=width_ge l r ap cp
  have wp:0<W:=zero_lt_one.trans_le w1
  have zz:0<W*q:=mul_pos wp qp
  have slack:(4*A+C)*cubic n p≤W*q/2:=by
    have w:=mul_le_mul w2 sm dp.le wp.le
    change 2*(4*A+C)*cubic n p≤W*q at w
    linarith only [w]
  have var:64*loss n d*cost l r (2*A/p)≤(W*q)^2:=by
    rw [mul_pow,show 64*loss n d*cost l r (2*A/p)=64*factor l r A*(loss n d/p) by
      unfold factor cost;ring]
    have fp:=factor_pos l r ap
    exact mul_le_mul w3 dim (div_nonneg (zero_le_one.trans (loss_ge n dn))
      (Nat.cast_nonneg p)) (sq_nonneg _)
  have pt(t:ℝ)(ct:t∈S):
      (sample Q n).real {x|x∉(∅:Set (Rows n p)) ∧ W*q≤|f t x-meanCDF ν n Q t|}≤
        2*exp (-3*loss n d):=by
    apply le_trans _ (red_prob src lp lr ν (tp t ct) ap (zero_lt_one.trans_le
      (loss_ge n dn)) zz eu var)
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro x ⟨_,h⟩
    by_cases hx:x∈E
    · simp only [f,if_pos hx,sub_self,abs_zero] at h;exact False.elim (not_lt.mpr h zz)
    simp only [f,if_neg hx] at h
    obtain ⟨_,_,_,b⟩:=discard (ok x hx t ct)
    have v:|wildCDF ν t x-reduced ν t A x|≤2*A*cubic n p:=b _ le_rfl
    have z:=red_comparison ap dp.le (ref t ct)
    rw [abs_sub_comm] at z
    have k:=h.trans ((abs_sub_le _ (reduced ν t A x) _).trans (add_le_add v
      ((abs_sub_le _ (redMean ν n Q t A) _).trans (add_le_add le_rfl z))))
    change W*q/2≤_
    linarith only [k,slack]
  obtain ⟨D,me,pr,b⟩:=grid (n:=n) f mono (meanCDF ν n Q) (mean_mem Q ν n) S ∅
    (by positivity:0≤2*exp (-3*loss n d)) pt
  rw [measureReal_empty,zero_add] at pr
  refine ⟨D,me,(dom D me).trans (add_le_add
    ((mul_le_mul_of_nonneg_left pr (exp_nonneg d)).trans (grid_mass n dn)) le_rfl),?_⟩
  intro x hx dx t ct
  simpa only [f,if_neg hx] using b x dx t ct

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 25. Uniform conditional concentration -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

/-- A simultaneous band about the reference mean, on one measurable event. -/
theorem cdf_band (wt:matching ν B) (mn:0≤M) (kp:0<K) (ep:0<η)
    (lp:0<l) (lr:l≤r):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p)
      (F:Mat p) (d q:ℝ),dataClass P M κ K→dataClass Q M κ K→
      (∀i j,(∑k,F i k*F j k)=correl P i j)→(∀i j,(∑k,F i k*F j k)=correl Q i j)→
      Source n Q l r→0≤d→Dom n P Q d q→cubic n p≤q→loss n d/p≤q^2→
      ∃E:Set (Rows n p),MeasurableSet E ∧ (sample P n).real E≤C*q ∧
        ∀x,x∉E→∀t,curve F t∈Icc η (1-η)→|wildCDF ν t x-meanCDF ν n Q t|≤C*q:=by
  obtain ⟨A,D,ap,dp,est⟩:=uniform_adaptive (κ:=κ) wt mn kp ep
  let W:=width l r A D
  have w1:1≤W:=(width_ge l r ap dp).1
  have wp:=zero_lt_one.trans_le w1
  let C:=D+W+10
  refine ⟨C,by unfold C;positivity,?_⟩
  intro n p hn hp P Q F d q data ref f g src dn dom sm dim
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  have qp:=(cube_cost n p).2.2.trans_le sm
  have floor:=(cube_cost n p).1.trans sm
  by_cases eu:W*q≤1
  · obtain ⟨E,me,pr,ok⟩:=est n p P F data f
    obtain ⟨B,_,pb,v⟩:=est n p Q F ref g
    let S:={t|curve F t∈Icc η (1-η)}
    have tail (t)(ct:t∈S):(sample Q n).real {x|¬adaptive ν t A (cubic n p) x}≤D*cubic n p:=by
      apply le_trans _ pb
      apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      exact Classical.byContradiction fun out=>hx (v x out t ct)
    obtain ⟨Z,mz,pz,good⟩:=trimmed_grid src lp lr ap dp dn dom sm dim S E
      ok (fun _ ct=>radius_nonneg ep ct) tail eu
    refine ⟨E∪Z,me.union mz,?_,?_⟩
    · apply (measureReal_union_le ..).trans
      unfold C
      rw [show 8/(n:ℝ)=8*(1/(n:ℝ)) by ring] at pz
      linarith only [pz,pr,floor,mul_le_mul_of_nonneg_left sm dp.le,mul_pos wp qp,qp]
    intro x hx t ct
    apply (good x (fun y=>hx (Or.inl y)) (fun y=>hx (Or.inr y)) t ct).trans
    change W*q+1/(n:ℝ)≤C*q
    unfold C
    linarith only [floor,mul_pos dp qp,qp]
  have low:1≤C*q:=(le_of_not_ge eu).trans (mul_le_mul_of_nonneg_right (by unfold C;linarith) qp.le)
  exact ⟨∅,MeasurableSet.empty,by rw [measureReal_empty];linarith,fun x _ t _=>
    (ScaleMix.unit_dist (wildCDF_mem ν t x) (mean_mem Q ν n t)).trans low⟩

/-- No projected gap is needed for concentration about the actual fitted mean. -/
theorem source_band (wt:matching ν B) (mn:0≤M) (kp:0<K) (ep:0<η)
    (lp:0<l) (lr:l≤r):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p)
      (F:Mat p),dataClass P M κ K→(∀i j,(∑k,F i k*F j k)=correl P i j)→
      Source n P l r→
      ∃E:Set (Rows n p),MeasurableSet E ∧ (sample P n).real E≤C*cubic n p ∧
        ∀x,x∉E→∀t,curve F t∈Icc η (1-η)→
          |wildCDF ν t x-meanCDF ν n P t|≤C*(cubic n p+noise n p):=by
  obtain ⟨A,D,ap,dp,est⟩:=uniform_adaptive (κ:=κ) wt mn kp ep
  let W:=width l r A D
  have wp:0<W:=zero_lt_one.trans_le (width_ge l r ap dp).1
  let C:=D+W+10
  refine ⟨C,by unfold C;positivity,?_⟩
  intro n p hn hp P F data f src
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  let q:=cubic n p+noise n p
  have dp':=(cube_cost n p).2.2
  have nn:0≤noise n p:=sqrt_nonneg _
  have sm:cubic n p≤q:=le_add_of_nonneg_right nn
  have qp:=dp'.trans_le sm
  have floor:=(cube_cost n p).1
  by_cases eu:W*q≤1
  · obtain ⟨E,me,pr,ok⟩:=est n p P F data f
    let S:={t|curve F t∈Icc η (1-η)}
    have tail (t)(ct:t∈S):(sample P n).real {x|¬adaptive ν t A (cubic n p) x}≤D*cubic n p:=by
      apply le_trans _ pr
      apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      exact Classical.byContradiction fun out=>hx (ok x out t ct)
    have dim:loss n 0/p≤q^2:=by
      rw [loss,add_zero,←noise_sq n p]
      exact pow_le_pow_left₀ nn (le_add_of_nonneg_left dp'.le) _
    obtain ⟨Z,mz,pz,good⟩:=trimmed_grid src lp lr ap dp le_rfl (dom_self n P) sm dim S E
      ok (fun _ ct=>radius_nonneg ep ct) tail eu
    refine ⟨E∪Z,me.union mz,?_,?_⟩
    · apply (measureReal_union_le ..).trans
      unfold C
      rw [show 8/(n:ℝ)=8*(1/(n:ℝ)) by ring] at pz
      linarith only [pz,pr,floor,mul_pos wp dp',dp']
    intro x hx t ct
    apply (good x (fun y=>hx (Or.inl y)) (fun y=>hx (Or.inr y)) t ct).trans
    change W*q+1/(n:ℝ)≤C*q
    unfold C
    have low:1/(n:ℝ)≤q:=floor.trans sm
    apply (add_le_add le_rfl low).trans
    rw [←add_one_mul W q]
    exact mul_le_mul_of_nonneg_right (by linarith only [dp]) qp.le
  have low:1≤C*q:=(le_of_not_ge eu).trans (mul_le_mul_of_nonneg_right (by unfold C;linarith) qp.le)
  exact ⟨∅,MeasurableSet.empty,by rw [measureReal_empty];unfold C;positivity,fun x _ t _=>
    (ScaleMix.unit_dist (wildCDF_mem ν t x) (mean_mem P ν n t)).trans low⟩

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 26. Inversion at every central level of the exact left quantile -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

variable [NeZero p] {F:Mat p}

/-- On a single sample, the band holds at every central conditional cutoff. -/
theorem invert (std:standardRows P) (fac:∀i j,(∑k,F i k*F j k)=correl P i j)
    (ep:0<η) (dp:0<d)
    {x:Rows n p} (bd:∀t,curve F t∈Icc (η/2) (1-η/2)→|wildCDF ν t x-curve F t|≤d)
    (a:ℝ) (ha:a∈Icc η (1-η)):
    |curve F (fitted ν a x)-a|≤(2+4/η)*d:=by
  have hp:=half_pos ep
  by_cases sm:2*d≤η/2
  · have lc:a-2*d∈Icc (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
    have rc:a+2*d∈Icc (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
    let u:=factorRadius F (a-2*d)
    let v:=factorRadius F (a+2*d)
    have l:curve F u=a-2*d:=reference_level P F std fac hp lc
    have r:curve F v=a+2*d:=reference_level P F std fac hp rc
    have left:=bd u (l.symm ▸ lc)
    have right:=bd v (r.symm ▸ rc)
    have b:=cutoff_bracket ν x (l:=u) (r:=v) (a:=a)
      (by linarith only [(abs_le.mp left).2,l,dp]) (by linarith only [(abs_le.mp right).1,r,dp])
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity:0≤4/η) (a:=2)) dp.le)
    exact abs_le.mpr ⟨by linarith only [curve_mono F b.1,l],by linarith only [curve_mono F b.2,r]⟩
  have one:1≤4/η*d:=by rw [div_mul_eq_mul_div,le_div_iff₀ ep];linarith only [sm]
  apply (ScaleMix.unit_dist (curve_range F _) ⟨ep.le.trans ha.1,ha.2.trans (by linarith)⟩).trans
  rw [add_mul];linarith only [one,dp]

/-- The CDF in both conclusions is the true distribution of the observed maximum. -/
def fittedBand (ν:ProbabilityMeasure ℝ) (P:RowLaw p) (F:Mat p) (η d:ℝ) (x:Rows n p):Prop:=
  (∀t,curve F t∈Icc (η/2) (1-η/2)→|wildCDF ν t x-rectangleMass P n (cube t)|≤d) ∧
  ∀a∈Icc η (1-η),|rectangleMass P n (cube (fitted ν a x))-a|≤d

theorem band_lift (std:standardRows P) (fac:∀i j,(∑k,F i k*F j k)=correl P i j)
    (ep:0<η) (dp:0<d)
    (pop:∀t,|rectangleMass P n (cube t)-curve F t|≤q)
    {x:Rows n p} (bd:∀t,curve F t∈Icc (η/2) (1-η/2)→|wildCDF ν t x-curve F t|≤d):
    fittedBand ν P F η (q+(2+4/η)*d) x:=by
  constructor
  · intro t ct
    apply (abs_sub_le _ (curve F t) _).trans
    rw [abs_sub_comm (curve F t),add_comm q]
    refine add_le_add ((bd t ct).trans ?_) (pop t)
    exact le_mul_of_one_le_left dp.le (by linarith [show 0≤4/η by positivity])
  intro a ha
  exact (abs_sub_le _ (curve F (fitted ν a x)) _).trans
    (add_le_add (pop _) (invert std fac ep dp bd a ha))

end SelfNormalized.WildCube.Rotation
end
end

/-! ## 27. Simultaneous conditional CDF and fitted probability content bounds -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology Matrix
noncomputable section
namespace SelfNormalized.WildCube.Rotation
open Experiments Specification PositiveScalar Gaussian Concentration Dense
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube Replica
open Leverage (colPrice adaptive adaptive_price deletion dominates cubic cube_cost uniform_adaptive)
open OrdinaryWildThreeHalves (dataClass)
variable {M S b ρ β A C e d L l r : ℝ} {P Q U:RowLaw p}
open OrdinaryWildThreeHalves.Move (design)
open Information (changes changes_m Coupled)
variable {m q:ℝ}

theorem conditional_control (h:Parameters ν B η β M κ K b ρ) (z:Bool):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p)
      (F:Mat p) (d q:ℝ),Data S M κ K b ρ n P→(z=true→RetainedJoin.third P)→
      Representation Q F→(∀i j,(∑k,F i k*F j k)=correl P i j)→
      0≤d→Dom n P Q d q→Information.rate z n p≤q→cubic n p≤q→loss n d/p≤q^2→
      ∃E:Set (Rows n p),MeasurableSet E ∧ (sample P n).real E≤C*q ∧
        ∀x,x∉E→fittedBand ν P F η (C*q) x:=by
  have ep:=h.eta_pos
  have hp:=half_pos ep
  have kp:=h.lower.trans_le h.ordered
  obtain ⟨C,S,cp,sp,pop⟩:=Information.population h z
  obtain ⟨J,T,jp,_,bias⟩:=q_gaussian_bias
    (gaussian_parameters h.weights hp (by linarith [h.eta_lt]) h.lower h.ordered)
  obtain ⟨V,vp,H⟩:=cdf_band (κ:=κ) h.weights
    (show 0≤max M 3 by linarith [le_max_right M 3]) kp hp h.lower h.ordered
  refine ⟨C+(2+4/η)*(V+J),S,by positivity,sp,?_⟩
  intro n p hn hpp P Q F d q data third rep fac dn dom rate sm dim
  have gd:=Information.gaussian_input data fac rep h.lower T
  have qp:=(cube_cost n p).2.2.trans_le sm
  obtain ⟨E,me,pe,g⟩:=H n p P Q F d q (increase (design data) (le_max_left ..))
    (increase (design gd) (le_max_right ..)) fac rep.gram (gaussian_source rep gd.spectrum)
    dn dom sm dim
  have cost:V≤C+(2+4/η)*(V+J):=by
    have w:=le_mul_of_one_le_left (add_pos vp jp).le
      (show 1≤2+4/η by linarith [show 0≤4/η by positivity])
    linarith
  refine ⟨E,me,pe.trans (mul_le_mul_of_nonneg_right cost qp.le),?_⟩
  intro x hx
  rw [add_mul,mul_assoc (2+4/η)]
  apply band_lift data.std fac ep (mul_pos (add_pos vp jp) qp)
  · exact fun t=>(pop n p P F data fac third t).trans (mul_le_mul_of_nonneg_left rate cp.le)
  intro t ct
  rw [add_mul]
  exact (abs_sub_le _ (meanCDF ν n Q t) _).trans (add_le_add (g x hx t ct)
    ((bias n p Q F gd rep t ct).trans (mul_le_mul_of_nonneg_left
      ((Information.rate_lower z n p).trans rate) jp.le)))

/-- One event for all central radii and all central levels. -/
theorem conditional_second (h:Parameters ν B η β M κ K b ρ):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P Q:RowLaw p)
      (F:Mat p) (d:ℝ),Data S M κ K b ρ n P→Representation Q F→
      (∀i j,(∑k,F i k*F j k)=correl P i j)→0≤d→Dom n P Q d (relaxed n p)→
      1+log n+d≤p*(relaxed n p)^2→
      ∃E:Set (Rows n p),MeasurableSet E ∧ (sample P n).real E≤C*relaxed n p ∧
        ∀x,x∉E→fittedBand ν P F η (C*relaxed n p) x:=by
  obtain ⟨C,S,cp,sp,H⟩:=conditional_control h false
  refine ⟨C*4,S,by positivity,sp,?_⟩
  intro n p hn hp P Q F d data rep fac dn dom sm
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have rp:=relaxed_pos n p
  have grow:relaxed n p≤4*relaxed n p:=by linarith
  have dim:loss n d/p≤(relaxed n p)^2:=(div_le_iff₀ pp).mpr (by unfold loss;linarith only [sm])
  rw [mul_assoc]
  exact H n p P Q F d _ data (by simp) rep fac dn
    (fun E m=>(dom E m).trans (add_le_add le_rfl grow)) grow (cube_rel n p)
    (dim.trans (pow_le_pow_left₀ rp.le grow _))

theorem gaussian_conditional (wt:matching ν B) (ep:0<η) (eu:η<1/2) (kp:0<κ) (ku:κ≤K):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (F:Mat p),
      Representation P F→standardRows P→spectralBounds P κ K→
      (n:ℝ)^2≤p*(ell p)^4*(1+log n)^9→
      ∃E:Set (Rows n p),MeasurableSet E ∧ (sample P n).real E≤C*relaxed n p ∧
        ∀x,x∉E→fittedBand ν P F η (C*relaxed n p) x:=by
  obtain ⟨C,S,cp,_,H⟩:=conditional_second (gaussian_parameters wt ep eu kp ku)
  refine ⟨C,cp,?_⟩
  intro n p hn hp P F rep std sp size
  have rp:=relaxed_pos n p
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have v:noise n p≤relaxed n p:=(noise_le size).trans (Information.rate_lower false n p)
  apply H n p P P F 0 (gaussian_data rep std sp kp S n) rep rep.gram le_rfl
  · intro E m;simpa using le_add_of_nonneg_right (a:=(sample P n).real E) rp.le
  have u:=pow_le_pow_left₀ (show 0≤noise n p from sqrt_nonneg _) v 2
  rw [noise_sq,div_le_iff₀ pp] at u
  linarith only [u]

end SelfNormalized.WildCube.Rotation
end
end
