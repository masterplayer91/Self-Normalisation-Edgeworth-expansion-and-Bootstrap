import Theorem43SingleRankFit
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# Theorem 4.3, the ordinary single wild procedure over central levels

This file studies signed coverage and the fitted left quantile on the same data.
The bootstrap centers the rows and recomputes each denominator. No second
bootstrap sample or randomized level is used by the procedure.

The results are in SelfNormalized.WildCube.Quantile.
* integrated_square removes a logarithm from the level-averaged rank loss.
* signed_intervals bounds the signed inverse-CDF correction in L¹ of the data.
* mixed_band is a local probability estimate for the centered bootstrap.
* coverage_intervals controls integrals of the actual signed coverage error.
* split_error and pointwise_remainder give the pointwise decomposition.
* integrated_remainder and weighted_expansion control its first two terms
  as an expansion of signed coverage over levels.

The upper bound on absolute coverage error uniformly in the nominal level
in Theorem43Single is not proved here. Even the integral results are signed.
-/

/-! ## 1. Probability coordinates and inversion of the graph -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
open scoped Classical
variable {l h u v : ℝ}

def box (l h x:ℝ) := max l (min x h)
theorem box_mem (le:l≤h) (x:ℝ) : box l h x∈Icc l h :=
  ⟨le_max_left ..,max_le le (min_le_right ..)⟩
theorem box_fix (q:u∈Icc l h) : box l h u=u :=
  (congrArg (max l) (min_eq_left q.2)).trans (max_eq_right q.1)
theorem box_shrink (q:u∈Icc l h) (x:ℝ) : |box l h x-u| ≤ |x-u| := by
  unfold box
  rcases le_total x h with d|d
  · rw [min_eq_left d]
    rcases le_total l x with e|e
    · rw [max_eq_right e]
    rw [max_eq_left e,abs_of_nonpos (sub_nonpos.mpr q.1),
      abs_of_nonpos (sub_nonpos.mpr (e.trans q.1))];linarith
  rw [min_eq_right d,max_eq_right (q.1.trans q.2),abs_of_nonneg (sub_nonneg.mpr q.2),
    abs_of_nonneg (sub_nonneg.mpr (q.2.trans d))];linarith

def stepAt (x t:ℝ) : ℝ:= if t≤x then 1 else 0
def move (x y t:ℝ):ℝ:= stepAt x t - stepAt y t
theorem stepAt_m {α:Type*} [MeasurableSpace α] {f g:α→ℝ} (mf:Measurable f) (mg:Measurable g):
    Measurable (fun x=>stepAt (f x) (g x)) :=
  Measurable.ite (measurableSet_le mg mf) measurable_const measurable_const

theorem stepAt_bound (x t:ℝ) : stepAt x t ∈ Icc (0:ℝ) 1:=by
  unfold stepAt; split <;>simp

theorem move_bound (x y t:ℝ):|move x y t|≤1 :=
  ScaleMix.unit_dist (stepAt_bound x t) (stepAt_bound y t)

abbrev interval (l h:ℝ) := (volume:Measure ℝ).restrict (Icc l h)

theorem heads (f:ℝ→ℝ) (q:v∈Icc l h):
    (∫t in Icc l h,f t*stepAt v t) = ∫t in Icc l v,f t:=by
  have e : (fun t=> f t*stepAt v t) = (Iic v).indicator f:=by
    funext t;by_cases z:t≤v <;>simp [stepAt,Set.indicator,z]
  rw [e,setIntegral_indicator measurableSet_Iic]
  suffices e : Icc l h ∩ Iic v = Icc l v by rw [e]
  ext t; simp only [mem_inter_iff,mem_Icc,mem_Iic]
  exact ⟨fun b=>⟨b.1.1,b.2⟩,fun b=>⟨⟨b.1,b.2.trans q.2⟩,b.2⟩⟩

theorem step_int (l h x:ℝ) : Integrable (stepAt x) (interval l h):=by
  apply (integrable_const (1:ℝ)).mono' (stepAt_m measurable_const measurable_id).aestronglyMeasurable
  exact ae_of_all _ (fun t=>by
    rw [id_eq,Real.norm_eq_abs,abs_of_nonneg (stepAt_bound x t).1];exact (stepAt_bound x t).2)

theorem linear_int (l h x y:ℝ) :
    Integrable (fun t=> (t-x)*stepAt y t) (interval l h):=by
  have a:=((continuous_id.sub (continuous_const (y:=x))).integrableOn_Icc (μ:=volume) (a:=l) (b:=h))
  refine a.norm.mono' (Measurable.mul (measurable_id.sub_const x)
    (stepAt_m measurable_const measurable_id)).aestronglyMeasurable ?_
  filter_upwards with z
  change ‖(z-x)*stepAt y z‖≤‖z-x‖
  rw [norm_mul,Real.norm_eq_abs (stepAt y z),abs_of_nonneg (stepAt_bound y z).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (stepAt_bound y z).2

theorem mass (uv:u∈Icc l h) (vv:v∈Icc l h):
    (∫t in Icc l h, move v u t)=v-u:=by
  have e (x:ℝ) (q:x∈Icc l h): (∫t in Icc l h,stepAt x t)=x-l:=by
    simpa only [one_mul,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr q.1)] using heads (fun _=>1) q
  unfold move; rw [integral_sub (step_int ..) (step_int ..),e _ vv,e _ uv];ring

theorem moment (uv:u∈Icc l h) (vv:v∈Icc l h):
    (∫t in Icc l h, (t-u)*move v u t)=(v-u)^2/2:=by
  have e (x:ℝ) (q:x∈Icc l h):
      (∫t in Icc l h,(t-u)*stepAt x t)=(x^2-l^2)/2-(x-l)*u:=by
    rw [heads (fun t=>t-u) q,integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le q.1,
      intervalIntegral.integral_sub (f:=fun x:ℝ=>x) (g:=fun _=>u) (continuous_id.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,
      smul_eq_mul]
  simp only [move,mul_sub]
  rw [integral_sub (linear_int ..) (linear_int ..),e _ vv,e _ uv];ring

theorem sign_move (x y z:ℝ): (z-y)*move x y z = |z-y| * |move x y z|:=by
  rcases le_total z y with a|a
  · rw [abs_of_nonpos (sub_nonpos.mpr a)]
    have hz:move x y z≤0:=by
      unfold move; rw [show stepAt y z = 1 by exact if_pos a];exact sub_nonpos.mpr (stepAt_bound x z).2
    rw [abs_of_nonpos hz,neg_mul_neg]
  rcases a.eq_or_lt with rfl|lt
  · simp
  have hz:0≤move x y z:=by
    unfold move; rw [show stepAt y z = 0 by exact if_neg (not_le.mpr lt),sub_zero];exact (stepAt_bound x z).1
  rw [abs_of_nonneg (sub_nonneg.mpr a),abs_of_nonneg hz]

structure Dual (l h:ℝ) (f q:ℝ→ℝ) : Prop where
  ord : l<h
  fm : Measurable f
  f_range : ∀ t ∈ Icc l h, f t ∈ Icc l h
  q_range : ∀ u ∈ Icc l h, q u ∈ Icc l h
  left : ∀ u ∈ Ioo l h,∀t ∈ Icc l h, u ≤ f t → q u ≤ t
  right : ∀ u ∈ Ioo l h,∀t ∈ Icc l h, f t < u → t ≤ q u

variable {f q:ℝ→ℝ}
theorem avoid (x:ℝ) : ∀ᵐ t:ℝ ∂volume,t≠x := by
  rw [ae_iff];simp

theorem Dual.switch (d:Dual l h f q) (um:u∈Ioo l h) :
    (fun t=>move t (f t) u) =ᵐ[interval l h] move (q u) u:=by
  change ∀ᵐ t ∂interval l h, move t (f t) u=move (q u) u t
  rw [interval,ae_restrict_iff' measurableSet_Icc]
  filter_upwards [show ∀ᵐ t:ℝ ∂volume,t≠q u from avoid _,
     show ∀ᵐ t:ℝ ∂volume,t≠u from avoid _] with t nt nu tm
  have eq:t≤q u ↔ ¬u≤f t:=by
    refine ⟨fun z h0=>nt (le_antisymm z (d.left u um t tm h0)),?_⟩
    exact fun z=>d.right u um t tm (lt_of_not_ge z)
  have e:t≤u ↔ ¬u≤t:=⟨fun z zz=>nu (le_antisymm z zz),fun z=>(lt_of_not_ge z).le⟩
  simp only [move,stepAt,eq,e]
  split_ifs <;>norm_num

theorem inside (l h:ℝ) : ∀ᵐ u ∂interval l h,u∈Ioo l h:=by
  rw [interval,ae_restrict_iff' measurableSet_Icc]
  filter_upwards [show ∀ᵐ u:ℝ ∂volume,u≠l from avoid _,
    show ∀ᵐ u:ℝ ∂volume,u≠h from avoid _] with u nl nh hu
  exact ⟨lt_of_le_of_ne hu.1 (Ne.symm nl),lt_of_le_of_ne hu.2 nh⟩

abbrev kernel (f:ℝ→ℝ) (t u:ℝ):=move t (f t) u
theorem kernel_m (fm:Measurable f):Measurable (Function.uncurry (kernel f)):=
  (stepAt_m measurable_fst measurable_snd).sub (stepAt_m (fm.comp measurable_fst) measurable_snd)

theorem moment_int (l h x y:ℝ) :
    Integrable (fun t=> (t-y)*move x y t) (interval l h):=by
  simp only [move,mul_sub]
  exact (linear_int ..).sub (linear_int ..)

theorem int_Icc {l h:ℝ} {g:ℝ → ℝ} (gm:Measurable g) {c:ℝ}
    (bound:∀t∈Icc l h, |g t|≤c):Integrable g (interval l h):=by
  apply (integrable_const c).mono' gm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with t ht
  exact (Real.norm_eq_abs _).trans_le (bound _ ht)

theorem on_square {g:ℝ→ℝ→ℝ} (gm:Measurable (Function.uncurry g)) {c:ℝ}
    (bound:∀t∈Icc l h,∀u∈Icc l h,|g t u|≤c):
    Integrable (Function.uncurry g) ((interval l h).prod (interval l h)):=by
  apply (integrable_const c).mono' gm.aestronglyMeasurable
  have b: ∀ᵐ t ∂(interval l h),t∈Icc l h:=ae_restrict_mem measurableSet_Icc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae b, Measure.quasiMeasurePreserving_snd.ae b] with z ht hu
  rw [Real.norm_eq_abs];exact bound _ ht _ hu

theorem width (b: u ∈ Icc l h) (c:v∈Icc l h): |u-v|≤h-l:=
  abs_le.mpr ⟨by linarith [b.1,c.2],by linarith [b.2,c.1]⟩

theorem Dual.energy (d:Dual l h f q) :
    (∫u in Icc l h, (q u-u)^2) = ∫t in Icc l h,(f t-t)^2:=by
  let g:=fun t u=>(t-u)*kernel f t u
  have gi: Integrable (Function.uncurry g) ((interval l h).prod (interval l h)):=by
    apply on_square (g:=g) (c:=h-l) ((measurable_fst.sub measurable_snd).mul (kernel_m d.fm))
    intro t ht u hu
    dsimp only [g];rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (move_bound ..)).trans (width ht hu)
  have z:=integral_integral_swap gi
  have v: (fun t=>∫u,g t u ∂interval l h) =ᵐ[interval l h] fun t=>(f t-t)^2/2:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with t ht
    refine (integral_congr_ae (g:=fun u=>(u-t)*move (f t) t u) ?_).trans (moment ht (d.f_range _ ht))
    exact ae_of_all _ fun u=>by unfold g kernel move;ring
  have w: (fun u=>∫t,g t u ∂interval l h) =ᵐ[interval l h] fun u=>(q u-u)^2/2:=by
    filter_upwards [inside l h] with u hu
    have h0:=Ioo_subset_Icc_self hu
    refine (integral_congr_ae (g:=fun t=>(t-u)*move (q u) u t) ?_).trans (moment h0 (d.q_range _ h0))
    filter_upwards [d.switch hu] with t ht
    exact congrArg ((t-u)*·) ht
  rw [integral_congr_ae v,integral_congr_ae w,integral_div,integral_div] at z
  exact (div_left_inj' (two_ne_zero' ℝ)).mp z.symm

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 2. Testing the inverse against Lipschitz functions -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
variable {l h u v : ℝ} {f q:ℝ→ℝ}
def aux (l h:ℝ)(f w:ℝ→ℝ) (t:ℝ):=
  ∫u in Icc l h,(w u-w t)*kernel f t u

theorem weighted_int (d:Dual l h f q) {w:ℝ→ℝ} (wm:Measurable w)
    {B:ℝ} (wb:∀ y∈Icc l h,|w y|≤B) :
    Integrable (Function.uncurry fun t u=>w u*kernel f t u) ((interval l h).prod (interval l h)):=by
  apply on_square (g:=fun t u=>w u*kernel f t u) (c:=B)
    ((wm.comp measurable_snd).mul (kernel_m d.fm))
  intro t _ u hu
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (move_bound ..)).trans (wb _ hu)

theorem Dual.exchange (d:Dual l h f q) {w:ℝ→ℝ} (wm:Measurable w)
    {B:ℝ} (wb:∀ y∈Icc l h,|w y|≤B) :
    (∫u in Icc l h, w u*(q u-u))-(∫t in Icc l h, w t*(t-f t)) =
    ∫t in Icc l h, aux l h f w t :=by
  let μ:=interval l h
  let g:=fun t u=>w u*kernel f t u
  have gi:Integrable (Function.uncurry g) (μ.prod μ):=weighted_int d wm wb
  have z:=integral_integral_swap gi
  have e:(fun u=>∫t,g t u ∂μ) =ᵐ[μ] fun u=>w u*(q u-u):=by
    filter_upwards [inside l h] with u hu
    have h0:=Ioo_subset_Icc_self hu
    dsimp only [g];rw [integral_const_mul,integral_congr_ae (d.switch hu),mass h0 (d.q_range _ h0)]
  rw [integral_congr_ae e] at z
  have y:Integrable (fun t=>w t*(t-f t)) μ:=by
    apply int_Icc (wm.mul (measurable_id'.sub d.fm)) (c:=B*(h-l))
    intro t ht; rw [abs_mul]
    exact mul_le_mul (wb _ ht) (width ht (d.f_range _ ht)) (abs_nonneg _)
      ((abs_nonneg _).trans (wb _ ht))
  have gi1:Integrable (fun t=>∫u,g t u ∂μ) μ:=gi.integral_prod_left
  change (∫u,w u*(q u-u) ∂μ)-(∫t,w t*(t-f t) ∂μ) = ∫t,aux l h f w t ∂μ
  rw [←z,←integral_sub gi1 y]
  refine integral_congr_ae ?_
  filter_upwards [gi.prod_right_ae,ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with t it ht
  have k : Integrable (kernel f t) μ := (step_int ..).sub (step_int ..)
  have mm:(∫u,kernel f t u ∂μ)=t-f t:=mass (d.f_range _ ht) ht
  change _ - w t*(t-f t) = _
  change Integrable (g t) μ at it
  rw [←mm,←integral_const_mul,←integral_sub it (k.const_mul (w t))]
  apply integral_congr_ae
  exact ae_of_all μ (fun u=>by dsimp only [g];ring)

theorem Dual.loss (d:Dual l h f q) {w:ℝ→ℝ} (wm:Measurable w)
    {B:ℝ} (wb:∀ y∈Icc l h,|w y|≤B) {L:ℝ}
    (lip:∀ t∈Icc l h,∀u∈Icc l h,|w u-w t|≤L*|u-t|):
    |(∫u in Icc l h, w u*(q u-u))-(∫t in Icc l h, w t*(t-f t))| ≤
    (L/2)*(∫t in Icc l h,(f t-t)^2):=by
  rw [d.exchange wm wb,←Real.norm_eq_abs]
  have ii:Integrable (fun t=>(f t-t)^2) (interval l h):=by
    apply int_Icc ((d.fm.sub measurable_id').pow_const 2) (c:=(h-l)^2)
    intro t ht
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (width (d.f_range _ ht) ht) _
  rw [←integral_const_mul]
  apply norm_integral_le_of_norm_le (ii.const_mul (L/2))
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with t ht
  have tz:=d.f_range _ ht
  have me:=moment ht tz
  have id:(L/2)*(f t-t)^2=∫u in Icc l h,L*((u-t)*move (f t) t u):=by
    rw [integral_const_mul,me];ring
  rw [id]
  apply norm_integral_le_of_norm_le ((moment_int ..).const_mul L)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with u hu
  rw [Real.norm_eq_abs,abs_mul,sign_move,show kernel f t u = -move (f t) t u by unfold kernel move;ring,
    abs_neg,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (lip t ht u hu) (abs_nonneg _)

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 3. Application to the exact centered conditional law -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
open scoped Classical
variable {l h:ℝ}
theorem box_m (l h:ℝ):Measurable (box l h) :=
  measurable_const.max (measurable_id'.min measurable_const)
theorem box_mono (l h:ℝ):Monotone (box l h) :=
  fun _ _ hy=>max_le_max le_rfl (min_le_min hy le_rfl)
theorem box_iff {y x:ℝ} (hy:y∈Ioo l h) : y≤box l h x ↔ y≤x:=by
  rw [box,le_max_iff,le_min_iff]
  simp [not_le.mpr hy.1,hy.2.le]
variable [NeZero p]
def reference (A:Factor p) (l h t:ℝ) := factorRadius A (box l h t)
def percent (ν:ProbabilityMeasure ℝ) (A:Factor p) (l h:ℝ) (x:Rows n p) (t:ℝ) :=
  wildCDF ν (reference A l h t) x
def inverse (ν:ProbabilityMeasure ℝ) (A:Factor p) (l h:ℝ) (x:Rows n p) (u:ℝ) :=
  content ν A (box l h u) x

structure Window (A:Factor p) (l h:ℝ) : Prop where
  pos : 0<l
  ord : l<h
  high : h<1
  hit : ∀s∈Icc l h,curve A (factorRadius A s)=s

variable {A:Factor p}
omit [NeZero p] in
theorem Window.at_ref (d:Window A l h) (s:ℝ) :curve A (reference A l h s)=box l h s:=
  d.hit _ (box_mem d.ord.le _)

omit [NeZero p] in
theorem Window.mono (d:Window A l h):Monotone (reference A l h):=by
  intro s t le
  have b:=box_mono l h le
  rcases b.eq_or_lt with e|lt
  · unfold reference; rw [e]
  by_contra! bad
  have v:=curve_mono A bad.le
  rw [d.at_ref,d.at_ref] at v
  exact not_le.mpr lt v

theorem invert (ac:(ν:Measure ℝ) ≪ volume) (x:Rows n p)
    {a:ℝ} (ap:0<a)(au:a<1) (r:ℝ):
    fitted ν a x ≤r ↔ a≤wildCDF ν r x:=by
  constructor
  · intro le
    apply le_trans _ (wildCDF_mono ν x le)
    dsimp only
    rw [Calibration.calibration ac x ap au]
    split <;>simp [au.le]
  intro y
  have z:wildCDF ν (-1) x < a:=by
    have emp:{w | Calibration.draw x w ≤ -1}=∅:=eq_empty_iff_forall_not_mem.mpr
      (fun w hw=>by have :=(Calibration.nonnegative x w).trans hw;norm_num at this)
    change (Gaussian.weights ν n).real {w | Calibration.draw x w ≤ -1} < a
    simp [emp,ap]
  exact (cutoff_bracket ν x z y).2

theorem percent_joint (d:Window A l h) (ν:ProbabilityMeasure ℝ) :
    Measurable (Function.uncurry (percent (n:=n) ν A l h)):=by
  let N:=Gaussian.weights ν n
  let g:=fun z:(Rows n p × ℝ) × Vec n=>weighted (centered z.1.1) z.2
  have gm:Measurable g:=by unfold g weighted centered;fun_prop
  have E:=measurableSet_le (TwoRunLaws.absolute_max_measurable.comp gm)
    (d.mono.measurable.comp (measurable_snd.comp measurable_fst))
  exact (measurable_measure_prodMk_left (ν:=N) E).ennreal_toReal

theorem inverse_joint (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume):
    Measurable (Function.uncurry (inverse (n:=n) ν A l h)):=by
  let g:=fun z:Rows n p × ℝ=> fitted ν (box l h z.2) z.1
  have gm:Measurable g:=by
    apply measurable_of_Iic
    intro r
    have e:g ⁻¹' Iic r={z:Rows n p × ℝ|box l h z.2≤wildCDF ν r z.1}:=by
      ext z
      have w:=box_mem d.ord.le z.2
      exact invert ac z.1 (d.pos.trans_le w.1) (w.2.trans_lt d.high) r
    rw [e]
    exact measurableSet_le ((box_m ..).comp measurable_snd)
      ((wildCDF_measurable ν r).comp measurable_fst)
  exact (curve_mono A).measurable.comp gm

theorem reciprocal (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume) (x:Rows n p):
    Dual l h (fun t=>box l h (percent ν A l h x t))
      (fun u=>box l h (inverse ν A l h x u)):=by
  have m:Measurable (percent ν A l h x):=
    show Measurable (fun t=>Function.uncurry (percent ν A l h) (x,t)) from (percent_joint (n:=n) d ν).comp ((measurable_const (a:=x)).prodMk (show Measurable (fun y:ℝ=>y) from measurable_id))
  refine ⟨d.ord,(box_m ..).comp m, fun t _=>box_mem d.ord.le _,
    fun u _=>box_mem d.ord.le _,?_,?_⟩
  · intro u hu t ht le
    have iq:=(invert ac x (d.pos.trans hu.1) (hu.2.trans d.high) (reference A l h t)).mpr
      ((box_iff hu).mp le)
    have a:=box_mono l h (curve_mono A iq)
    rw [d.at_ref,box_fix ht,box_fix ht] at a
    simpa only [inverse,box_fix (Ioo_subset_Icc_self hu),content] using a
  · intro u hu t ht lt
    have nq : ¬u≤percent ν A l h x t := fun y=>not_le.mpr lt ((box_iff hu).mpr y)
    have iq:=lt_of_not_ge (mt (invert ac x (d.pos.trans hu.1) (hu.2.trans d.high)
      (reference A l h t)).mp nq)
    have a:=box_mono l h (curve_mono A iq.le)
    rw [d.at_ref,box_fix ht,box_fix ht] at a
    simpa only [inverse,box_fix (Ioo_subset_Icc_self hu),content] using a

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 4. Integrated squared error at the fitted cutoff -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 440000
variable {l h u v : ℝ} {f q:ℝ→ℝ}

theorem box_margin (ep:0<η) (qm:u∈Icc η (1-η)) (vm:v∈Icc (0:ℝ) 1):
    (η/2)^2*(v-u)^2≤(box (η/2) (1-η/2) v-u)^2:=by
  have b:|v-u|≤1:=ScaleMix.unit_dist vm ⟨ep.le.trans qm.1,qm.2.trans (by linarith)⟩
  have z:η/2≤1-η/2:=by linarith [qm.1,qm.2]
  rw [←mul_pow,←sq_abs,abs_mul,abs_of_pos (half_pos ep),←sq_abs (box _ _ _-u)]
  apply pow_le_pow_left₀ (by positivity)
  have t:=mul_le_of_le_one_right (half_pos ep).le b
  unfold box
  by_cases s:v≤η/2
  · rw [min_eq_left (s.trans z),max_eq_left s]
    linarith [qm.1,neg_le_abs (η/2-u)]
  by_cases r:1-η/2≤v
  · rw [min_eq_right r,max_eq_right z]
    linarith [qm.2,le_abs_self (1-η/2-u)]
  rw [min_eq_left (le_of_not_ge r),max_eq_right (le_of_not_ge s)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [qm.1,qm.2])

theorem central_part (ep:0<η) (f:ℝ→ℝ) (fm:Measurable f)
    (ran:∀u,f u∈Icc (0:ℝ) 1):
    (η/2)^2 * (∫u in Icc η (1-η),(f u-u)^2) ≤
    ∫u in Icc (η/2) (1-η/2),(box (η/2) (1-η/2) (f u)-u)^2:=by
  let l:=η/2;let h:=1-η/2
  let F:=fun u=>(box l h (f u)-u)^2
  have fi:Integrable F (interval l h):=by
    apply int_Icc ((((box_m ..).comp fm).sub measurable_id').pow_const 2) (c:=(h-l)^2)
    intro u hu
    have le:=hu.1.trans hu.2
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (width (box_mem le _) hu) _
  have sub:Icc η (1-η) ⊆ Icc l h :=Icc_subset_Icc (by dsimp[l];linarith) (by dsimp[h];linarith)
  rw [←integral_const_mul]
  refine le_trans (b:=∫u in Icc η (1-η),F u) ?_ ?_
  · have m:Integrable (fun u=>(f u-u)^2) (interval η (1-η)):=by
      apply int_Icc ((fm.sub measurable_id').pow_const 2) (c:=1^2)
      intro u hu
      rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ScaleMix.unit_dist (ran u)
        ⟨ep.le.trans hu.1,hu.2.trans (by linarith)⟩) _
    apply integral_mono_ae (m.const_mul _) (fi.mono_measure (Measure.restrict_mono_set _ sub))
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc η (1-η)) measurableSet_Icc] with u hu
    exact box_margin ep hu (ran _)
  exact setIntegral_mono_set fi (ae_of_all _ fun _=>sq_nonneg _) (ae_of_all _ fun _ ht=>sub ht)

theorem joint_int {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]
    {g:X→ℝ→ℝ} (gm:Measurable (Function.uncurry g)) {C:ℝ}
    (bound:∀x,∀t∈Icc l h,|g x t|≤C):
    Integrable (Function.uncurry g) (μ.prod (interval l h)):=by
  apply (integrable_const C).mono' gm.aestronglyMeasurable
  have b: ∀ᵐ t ∂(interval l h),t∈Icc l h:=ae_restrict_mem measurableSet_Icc
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae b] with z ht
  rw [Real.norm_eq_abs];exact bound _ _ ht

theorem square_int {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]
    {g:X→ℝ→ℝ} (gm:Measurable (Function.uncurry g)) (ran:∀x t,g x t∈Icc (0:ℝ) 1)
    (lp:0<l)(hu:h<1):
    Integrable (Function.uncurry (fun x t=>(g x t-t)^2)) (μ.prod (interval l h)):=by
  apply joint_int (g:=fun x t=>(g x t-t)^2) μ ((gm.sub measurable_snd).pow_const 2) (C:=1^2)
  intro x t ht
  rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (ScaleMix.unit_dist (ran x t)
    ⟨lp.le.trans ht.1,ht.2.trans hu.le⟩) _

variable [NeZero p] {A:Factor p}
theorem square_side (d:Window A l h) (P:RowLaw p)(ν:ProbabilityMeasure ℝ)
    {v:ℝ} (vp:0≤v)
    (mse:∀t,curve A t∈Icc l h→(∫x,errSq ν t (curve A t) x ∂sample P n)≤v):
    let F:=percent (n:=n) ν A l h
    (∫x,(∫t in Icc l h,(F x t-t)^2) ∂sample P n) ≤ v:=by
  intro F
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have fi:=square_int μ (g:=F) (percent_joint d ν) (fun x t=>wildCDF_mem ν (reference A l h t) x) d.pos d.high
  rw [integral_integral_swap fi]
  have ii:Integrable (fun t=>∫x,(F x t-t)^2 ∂μ) (interval l h):=fi.integral_prod_right
  refine le_trans (integral_mono_ae ii (integrable_const v) ?_) ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with t ht
    have z:=mse (reference A l h t) (by rw [d.at_ref,box_fix ht];exact ht)
    rw [d.at_ref,box_fix ht] at z
    exact z
  · rw [interval,setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
    exact mul_le_of_le_one_left vp (max_le (by linarith [d.pos,d.high]) zero_le_one)

theorem slice_m {X:Type*} [MeasurableSpace X] {g:X→ℝ→ℝ} (gm:Measurable (Function.uncurry g)) (x:X):Measurable (g x):=
  gm.comp ((measurable_const (a:=x)).prodMk (show Measurable (fun y:ℝ=>y) from measurable_id))

theorem rounded (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume) (x:Rows n p):
    (∫u in Icc l h,(box l h (inverse ν A l h x u)-u)^2) ≤
    ∫t in Icc l h,(percent ν A l h x t-t)^2:=by
  let F:=percent ν A l h x
  have fm:Measurable F:=slice_m (g:=percent ν A l h) (percent_joint d ν) x
  have unit (t:ℝ) (ht:t∈Icc l h):|F t-t|≤1:=
    ScaleMix.unit_dist (wildCDF_mem ν (reference A l h t) x) ⟨d.pos.le.trans ht.1,ht.2.trans d.high.le⟩
  have qi:Integrable (fun t=>(F t-t)^2) (interval l h):=by
    apply int_Icc ((fm.sub measurable_id').pow_const 2) (c:=1^2)
    intro t ht;rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (unit t ht) _
  have bi:Integrable (fun t=>(box l h (F t)-t)^2) (interval l h):=by
    apply int_Icc ((((box_m l h).comp fm).sub measurable_id').pow_const 2) (c:=1^2)
    intro t ht;rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((box_shrink ht _).trans (unit t ht)) _
  rw [(reciprocal d ac x).energy]
  apply integral_mono_ae bi qi
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with t ht
  rw [←sq_abs,←sq_abs (F t-t)]
  exact pow_le_pow_left₀ (abs_nonneg _) (box_shrink ht _) _

theorem nested (ep:0<η) : Icc η (1-η)⊆Icc (η/2) (1-η/2):=
  Icc_subset_Icc (by linarith) (by linarith)

theorem central_window (ep:0<η) (eu:η<1/2) (P:RowLaw p) (A:Factor p)
    (std:standardRows P)(fac:∀i j,(∑k,A i k*A j k)=correl P i j):
    Window A (η/2) (1-η/2):=
  ⟨half_pos ep,by linarith,by linarith,fun _ ht=>reference_level P A std fac (half_pos ep) ht⟩

theorem integrated_square (par:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:RowLaw p)(A:Factor p),
      Data S M κ K b ρ n P → (∀i j,(∑k,A i k*A j k)=correl P i j) →
      (∫u in Icc η (1-η),(∫x,(content ν A u x-u)^2 ∂sample P n)) ≤ C*relaxed n p:=by
  obtain ⟨C,S,cp,sp,E⟩:=actual_mse par
  have ep:=par.eta_pos
  have eu:=par.eta_lt
  have ac:=par.weights.1
  refine ⟨C/(η/2)^2,S,by positivity,sp,?_⟩
  intro n p hn hp P A data fac
  let l:=η/2;let h:=1-η/2
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have d:=central_window ep eu P A data.std fac
  let F:=percent (n:=n) ν A l h
  let Q:=inverse (n:=n) ν A l h
  have im:=inverse_joint (n:=n) d ac
  have qi:=square_int μ (g:=Q) im (fun x u=>curve_range A (fitted ν (box l h u) x)) ep (by linarith:1-η<1)
  have fi:=square_int μ (g:=F) (percent_joint d ν) (fun x t=>wildCDF_mem ν (reference A l h t) x) d.pos d.high
  have y:(∫u in Icc η (1-η),(∫x,(content ν A u x-u)^2 ∂μ)) =
       ∫x,(∫u in Icc η (1-η),(Q x u-u)^2) ∂μ:=by
    rw [integral_integral_swap qi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc η (1-η)) measurableSet_Icc] with u hu
    simp only [Q,inverse,l,h,box_fix (nested ep hu)]
  rw [y,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm,←integral_const_mul]
  refine le_trans ?_ (square_side d P ν (mul_nonneg cp.le (relaxed_pos n p).le) (E n p P A data fac))
  apply integral_mono (qi.integral_prod_left.const_mul _) fi.integral_prod_left
  intro x
  have m:Measurable (Q x):=slice_m (g:=Q) im x
  exact (central_part ep (Q x) m (fun u=>curve_range A (fitted ν (box l h u) x))).trans (rounded d ac x)

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 5. Control at two endpoints of an arbitrary interval -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
variable {l h x y : ℝ} {f q:ℝ→ℝ}

def excess (g:ℝ→ℝ)(l h u:ℝ):= g u-box l h (g u)
def edge (f q:ℝ→ℝ) (u:ℝ):=|f u-u| * |q u-u|

theorem Dual.balance (d:Dual l h f q):
    (∫u in Icc l h, q u-u)=(∫t in Icc l h,t-f t):=by
  have z:=d.exchange (w:=fun _=>1) measurable_const (B:=1) (fun _ _=>le_of_eq (abs_one))
  simp only [aux,sub_self,zero_mul,integral_zero,one_mul,sub_eq_zero] at z
  exact z

theorem spill_int (m:Measurable f) (b:∀ u, f u∈Icc (0:ℝ) 1)
    (lp:0<l)(lh:l<h)(hu:h<1):Integrable (excess f l h) (interval l h):=by
  apply int_Icc (m.sub ((box_m _ _).comp m)) (c:=1)
  intro u _
  have c:=box_mem lh.le (f u)
  exact ScaleMix.unit_dist (b _) ⟨lp.le.trans c.1,c.2.trans hu.le⟩

theorem spill
    (lh:l<h)
    (low:∀u∈Icc l h, f u < l → f l ≤ f u ∧ u ≤ q l)
    (high:∀u∈Icc l h, h < f u → f u ≤ f h ∧ q h ≤ u):
    |∫u in Icc l h,excess f l h u| ≤ edge f q l + edge f q h:=by
  let J:=Icc l (q l)
  let K:=Icc (q h) h
  let e:=fun u=>J.indicator (fun _=>|f l-l|) u + K.indicator (fun _=>|f h-h|) u
  have a:Integrable (J.indicator (fun _=>|f l-l|)) (volume:Measure ℝ):=by
    apply (integrable_indicator_iff measurableSet_Icc).mpr; exact integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  have c:Integrable (K.indicator (fun _=>|f h-h|)) (volume:Measure ℝ):=by
    apply (integrable_indicator_iff measurableSet_Icc).mpr; exact integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  have ep (u:ℝ):0≤e u:=add_nonneg (indicator_nonneg (fun _ _=>abs_nonneg _) _)
    (indicator_nonneg (fun _ _=>abs_nonneg _) _)
  have est:∀u∈Icc l h,|excess f l h u|≤ e u:=by
    intro u ut
    by_cases vl:f u<l
    · obtain ⟨v,w⟩:=low u ut vl
      unfold excess box e
      rw [min_eq_left (vl.trans lh).le,max_eq_left vl.le,indicator_of_mem (show u∈J from ⟨ut.1,w⟩),
        abs_of_nonpos (sub_nonpos.mpr vl.le)]
      exact le_add_of_le_of_nonneg (by linarith [neg_le_abs (f l-l)]) (indicator_nonneg (fun _ _=>abs_nonneg _) _)
    by_cases vh:h<f u
    · obtain ⟨v,w⟩:=high u ut vh
      unfold excess box e
      rw [min_eq_right vh.le,max_eq_right lh.le,indicator_of_mem (show u∈K from ⟨w,ut.2⟩),
        abs_of_nonneg (sub_nonneg.mpr vh.le)]
      exact le_add_of_nonneg_of_le (indicator_nonneg (fun _ _=>abs_nonneg _) _)
        (by linarith [le_abs_self (f h-h)])
    rw [excess,box_fix (show f u∈Icc l h from ⟨not_lt.mp vl,not_lt.mp vh⟩),sub_self,abs_zero]
    exact ep u
  have ei:Integrable e volume:=a.add c
  apply le_trans (b:=∫u in Icc l h,e u)
  · rw [←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ei.integrableOn
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with u ut
    exact (Real.norm_eq_abs _).trans_le (est _ ut)
  apply (setIntegral_le_integral ei (ae_of_all _ ep)).trans
  unfold e J K
  rw [integral_add a c,integral_indicator_const _ measurableSet_Icc,integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc,Real.volume_real_Icc,smul_eq_mul,smul_eq_mul]
  unfold edge
  rw [mul_comm |f l-l|,mul_comm |f h-h|]
  exact add_le_add (mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (max_le (by linarith [neg_le_abs (q h-h)]) (abs_nonneg _)) (abs_nonneg _))

theorem balanced (d:Dual l h (fun t=>box l h (f t)) (fun u=>box l h (q u)))
    (lp:0<l) (hu:h<1) (fm:Measurable f) (qm:Measurable q)
    (fb:∀ t, f t∈Icc (0:ℝ) 1) (qb:∀u,q u∈Icc (0:ℝ) 1)
    (fo:Monotone f) (qo:Monotone q)
    (left:∀u∈Icc l h,∀t∈Icc l h,u≤f t→q u≤t)
    (right:∀u∈Icc l h,∀t∈Icc l h,f t<u→t≤q u):
    |(∫u in Icc l h,q u-u) - (∫t in Icc l h,t-f t)| ≤ 2*(edge f q l + edge f q h):=by
  have lh:=d.ord
  have ll: l∈Icc l h:=⟨le_rfl,lh.le⟩
  have hh: h∈Icc l h:=⟨lh.le,le_rfl⟩
  have fe:=spill (q:=q) (f:=f) lh
    (fun t ht lo=>⟨fo ht.1,right l ll t ht lo⟩)
    (fun t ht hi=>⟨fo ht.2,left h hh t ht hi.le⟩)
  have qe:=spill (q:=f) (f:=q) lh
    (fun u ut lo=>⟨qo ut.1,le_of_not_gt fun j=>not_le.mpr lo (right u ut l ll j)⟩)
    (fun u ut hi=>⟨qo ut.2,le_of_not_gt fun j=>not_le.mpr hi (left u ut h hh j.le)⟩)
  have qi:Integrable (fun u=>box l h (q u)-u) (interval l h):=
    int_Icc (((box_m l h).comp qm).sub measurable_id') (c:=h-l) fun u ut=>width (d.q_range u ut) ut
  have fi:Integrable (fun t=>t-box l h (f t)) (interval l h):=
    int_Icc (measurable_id'.sub ((box_m l h).comp fm)) (c:=h-l) fun t ht=>width ht (d.f_range _ ht)
  have e:(fun u=>q u-u)=fun u=>box l h (q u)-u+excess q l h u:=by funext;unfold excess;ring
  have g:(fun t=>t-f t)=fun t=>t-box l h (f t)-excess f l h t:=by funext;unfold excess;ring
  rw [e,g,integral_add qi (spill_int qm qb lp lh hu),integral_sub fi (spill_int fm fb lp lh hu),d.balance]
  rw [show edge q f l=edge f q l from mul_comm ..,show edge q f h=edge f q h from mul_comm ..] at qe
  apply abs_le.mpr
  constructor <;>linarith only [(abs_le.mp qe).1,(abs_le.mp qe).2,(abs_le.mp fe).1,(abs_le.mp fe).2]

variable [NeZero p] {A:Factor p}
theorem Window.order (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume)
    (x:Rows n p):
    Monotone (inverse ν A l h x) :=by
  intro s t le
  have sm:=box_mem d.ord.le s
  have tm:=box_mem d.ord.le t
  apply curve_mono A
  apply (invert ac x (d.pos.trans_le sm.1) (sm.2.trans_lt d.high) _).mpr
  exact (box_mono l h le).trans
    ((invert ac x (d.pos.trans_le tm.1) (tm.2.trans_lt d.high) _).mp le_rfl)

theorem path (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume) (x:Rows n p):
    let f:=percent ν A l h x
    let q:=inverse ν A l h x
    |(∫u in Icc l h,q u-u)-(∫t in Icc l h,t-f t)| ≤ 2*(edge f q l+edge f q h):=by
  intro f q
  have fm : Monotone f := (wildCDF_mono ν x).comp d.mono
  have qm : Monotone q :=d.order ac x
  refine balanced (reciprocal d ac x) d.pos d.high fm.measurable qm.measurable
    (fun t=>wildCDF_mem ν (reference A l h t) x)
    (fun u=>curve_range A (fitted ν (box l h u) x)) fm qm ?_ ?_
  · intro u hu t ht up
    have z:=(invert ac x (d.pos.trans_le hu.1) (hu.2.trans_lt d.high)
      (reference A l h t)).mpr up
    have a:=curve_mono A z
    rw [d.at_ref,box_fix ht] at a
    simpa only [q,inverse,box_fix hu,content] using a
  · intro u hu t ht up
    have z:=lt_of_not_ge (mt (invert ac x (d.pos.trans_le hu.1) (hu.2.trans_lt d.high)
      (reference A l h t)).mp (not_le_of_gt up))
    have a:=curve_mono A z.le
    rw [d.at_ref,box_fix ht] at a
    simpa only [q,inverse,box_fix hu,content] using a

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 6. The product of the two endpoint errors -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
variable {v:ℝ} [NeZero p] {A:Factor p} {l h:ℝ}
def rate (n p:ℕ):=√(1+log n)*relaxed n p
def bill (ν:ProbabilityMeasure ℝ) (A:Factor p) (a s:ℝ) (x:Rows n p):=
  s*errSq ν (factorRadius A a) a x + (content ν A a x-a)^2/s

theorem bill_covers (sp:0<v) (x y:ℝ):
    2*(|x| * |y|)≤v*x^2+y^2/v:=by
  rw [←sub_le_iff_le_add',le_div_iff₀ sp]
  nlinarith only [sq_nonneg (v*|x|-|y|),sq_abs (v*x),sq_abs y,
    show (v*|x|)^2=v^2*x^2 by rw [mul_pow,sq_abs]]

def correction (ν:ProbabilityMeasure ℝ) (A:Factor p) (u:ℝ) (x:Rows n p):=
  (content ν A u x-u)-(u-wildCDF ν (factorRadius A u) x)

def turn (ν:ProbabilityMeasure ℝ) (A:Factor p) (l h:ℝ) (x:Rows n p) (u:ℝ):=
  (inverse ν A l h x u-u)-(u-percent ν A l h x u)

theorem turn_eq (ν:ProbabilityMeasure ℝ) (A:Factor p) (x:Rows n p) {u:ℝ} (hu:u∈Icc l h):
    turn ν A l h x u=correction ν A u x:=by
  simp only [turn,inverse,percent,reference,box_fix hu,correction]

theorem turn_int (P:RowLaw p) (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume):
    Integrable (Function.uncurry (turn (n:=n) ν A l h)) ((sample P n).prod (interval l h)):=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  apply joint_int (g:=turn ν A l h) (sample P n)
    (((inverse_joint d ac).sub measurable_snd).sub (measurable_snd.sub (percent_joint d ν))) (C:=1+1)
  intro x u hu
  rw [turn_eq _ _ _ hu,correction]
  have um:u∈Icc (0:ℝ) 1:=⟨d.pos.le.trans hu.1,hu.2.trans d.high.le⟩
  exact (abs_sub ..).trans (add_le_add
    (ScaleMix.unit_dist (curve_range A (fitted ν u x)) um)
    (ScaleMix.unit_dist um (wildCDF_mem ν (factorRadius A u) x)))

theorem turn_bound (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume)
    {s:ℝ} (sp:0<s) (x:Rows n p):
    |∫u in Icc l h, turn ν A l h x u| ≤ bill ν A l s x+bill ν A h s x:=by
  let f:=percent ν A l h x
  let q:=inverse ν A l h x
  have fm:Monotone f:=(wildCDF_mono ν x).comp d.mono
  have qm:Monotone q:=d.order ac x
  have fi:Integrable (fun u=>u-f u) (interval l h):=by
    apply int_Icc (measurable_id'.sub fm.measurable) (c:=1)
    intro u hu
    exact ScaleMix.unit_dist ⟨d.pos.le.trans hu.1,hu.2.trans d.high.le⟩ (wildCDF_mem ν (reference A l h u) x)
  have qi:Integrable (fun u=>q u-u) (interval l h):=by
    apply int_Icc (qm.measurable.sub measurable_id') (c:=1)
    intro u hu
    exact ScaleMix.unit_dist (curve_range A (fitted ν (box l h u) x)) ⟨d.pos.le.trans hu.1,hu.2.trans d.high.le⟩
  have k(u:ℝ)(hu:u∈Icc l h):2*edge f q u ≤ bill ν A u s x:=by
    simp only [bill,edge,f,q,percent,reference,inverse,box_fix hu,errSq]
    exact bill_covers sp _ _
  have j:=path d ac x
  change |∫u in Icc l h,(q u-u)-(u-f u)|≤_
  rw [integral_sub qi fi]
  exact j.trans ((mul_add ..).trans_le (add_le_add (k _ ⟨le_rfl,d.ord.le⟩) (k _ ⟨d.ord.le,le_rfl⟩)))

theorem rate_pos (n p:ℕ)[NeZero n][NeZero p]:0<rate n p:=by
  have z:=Real.log_natCast_nonneg n
  exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (relaxed_pos n p)

theorem expected_bill (P:RowLaw p) (A:Factor p) (ν:ProbabilityMeasure ℝ)
    [NeZero n] (ap:0<a) (au:a<1) {J C:ℝ}
    (cdf:(∫x,errSq ν (factorRadius A a) a x ∂sample P n)≤J*relaxed n p)
    (rank:(∫x,(content ν A a x-a)^2 ∂sample P n)≤C*gridRate n p):
    let s:=√(1+log n)
    Integrable (bill ν A a s) (sample P n) ∧
      (∫x,bill ν A a s x ∂sample P n)≤(J+C)*rate n p:=by
  intro s
  have z:=Real.log_natCast_nonneg n
  have sp:0<s:=sqrt_pos.mpr (by linarith)
  have ss:s^2=1+log n:=sq_sqrt (by linarith)
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  have f:=(errSq_integrable (sample P n) ν (factorRadius A a) a).const_mul s
  have g:=(rank_int (n:=n) P A ν ap au).div_const s
  refine ⟨f.add g,?_⟩
  unfold bill
  rw [integral_add f g,integral_const_mul,integral_div]
  apply (add_le_add (mul_le_mul_of_nonneg_left cdf sp.le)
    (div_le_div_of_nonneg_right rank sp.le)).trans_eq
  unfold gridRate rate
  change s*_+C*(relaxed n p*(1+log n))/s=(J+C)*(s*relaxed n p)
  rw [←ss]
  field_simp;ring

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 7. Cancellation of signed quantile and CDF shifts -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
variable {l h:ℝ} [NeZero p] {A:Factor p}
def aggregate (ν:ProbabilityMeasure ℝ) (A:Factor p) (l h:ℝ) (x:Rows n p) :=
  ∫u in Icc l h,correction ν A u x

theorem aggregate_eq (ν:ProbabilityMeasure ℝ) (A:Factor p) (l h:ℝ) (x:Rows n p):
    aggregate ν A l h x=∫u in Icc l h,turn ν A l h x u:=by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with u hu
  exact (turn_eq ν A x hu).symm

theorem joint_terms (P:RowLaw p) (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume):
    Integrable (aggregate ν A l h) (sample P n) ∧
    Integrable (fun u=>∫x,correction ν A u x ∂sample P n) (interval l h) ∧
    (∫u in Icc l h,(∫x,correction ν A u x ∂sample P n)) =
      ∫x,aggregate ν A l h x ∂sample P n:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have j:=turn_int (n:=n) P d ac
  have e: (fun u=>∫x,turn ν A l h x u ∂μ) =ᵐ[interval l h] fun u=>∫x,correction ν A u x ∂μ:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with u hu
    simp only [turn_eq ν A _ hu]
  have w:aggregate (n:=n) ν A l h=fun x=>∫u in Icc l h,turn ν A l h x u:=
    funext (aggregate_eq ν A l h)
  rw [w]
  refine ⟨j.integral_prod_left,j.integral_prod_right.congr e,?_⟩
  exact (integral_congr_ae e.symm).trans (integral_integral_swap j).symm

theorem window_of_levels (ep:0<η) (P:RowLaw p) (A:Factor p)
    (std:standardRows P) (fac:∀i j,(∑k,A i k*A j k)=correl P i j)
    (hl:l∈Icc η (1-η)) (hh:h∈Icc η (1-η)) (lt:l<h):Window A l h:=
  ⟨ep.trans_le hl.1,lt,by linarith [hh.2],
   fun _ ht=>reference_level P A std fac ep ⟨hl.1.trans ht.1,ht.2.trans hh.2⟩⟩

/-- Signed cancellation on arbitrary subintervals of the central levels.
The absolute value is inside the data expectation. -/
theorem signed_intervals (par:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:RowLaw p)(A:Factor p),
      Data S M κ K b ρ n P → (∀i j,(∑k,A i k*A j k)=correl P i j) →
      ∀l∈Icc η (1-η),∀h∈Icc η (1-η),l<h →
        (∫x, |aggregate ν A l h x| ∂sample P n) ≤ C*rate n p:=by
  obtain ⟨J,S,jp,sp,F⟩:=actual_mse par
  obtain ⟨C,T,cp,_,Q⟩:=rank_square par
  refine ⟨2*(J+C),max S T,by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P A data fac l hl h hh lh
  have ep:=par.eta_pos
  have ac:=par.weights.1
  have d:=window_of_levels ep P A data.std fac hl hh lh
  let s:=√(1+log n)
  have sp':0<s:=sqrt_pos.mpr (by linarith [log_natCast_nonneg n])
  have pay (u:ℝ) (hu:u∈Icc η (1-η)):
      Integrable (bill ν A u s) (sample P n) ∧
      (∫x,bill ν A u s x ∂sample P n)≤(J+C)*rate n p:=by
    have eq:curve A (factorRadius A u)=u:=reference_level P A data.std fac ep hu
    have f:=F n p P A (data.restrict (le_max_left ..)) fac (factorRadius A u)
      (by rw [eq];exact nested ep hu)
    rw [eq] at f
    exact expected_bill P A ν (ep.trans_le hu.1) (by linarith [hu.2]) f
      (Q n p P A (data.restrict (le_max_right ..)) fac u hu)
  obtain ⟨li,lv⟩:=pay l hl
  obtain ⟨ri,rv⟩:=pay h hh
  have ag:=(joint_terms (n:=n) P d ac).1
  have g (x:Rows n p) : |aggregate ν A l h x|≤bill ν A l s x +bill ν A h s x:=by
    rw [aggregate_eq];exact turn_bound d ac sp' _
  have z:=integral_mono ag.abs (li.add ri) g
  simp only [Pi.add_apply,integral_add li ri] at z
  exact z.trans ((add_le_add lv rv).trans_eq (by ring))

theorem interchanged (P:RowLaw p) (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume):
    |∫u in Icc l h,(∫x,correction ν A u x ∂sample P n)|≤
       ∫x,|aggregate ν A l h x| ∂sample P n:=by
  rw [(joint_terms P d ac).2.2]
  exact abs_integral_le_integral_abs

theorem at_level (P:RowLaw p) (A:Factor p) (ν:ProbabilityMeasure ℝ) (n:ℕ)
    (ap:0<a) (au:a<1):
    (∫x,correction ν A a x ∂sample P n)=
      (∫x,content ν A a x ∂sample P n)-a+
        (Concentration.meanCDF ν n P (factorRadius A a)-a):=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have i:Integrable (content ν A a) μ:=by
    have m:Measurable (content (n:=n) ν A a):=(curve_mono A).measurable.comp (fitted_measurable ν ap au)
    exact Concentration.good_int μ m (fun x=>curve_range A (fitted ν a x))
  have j:=Concentration.good_int μ (wildCDF_measurable ν (factorRadius A a))
    (wildCDF_mem ν (factorRadius A a))
  have il:Integrable (fun x=>content ν A a x-a) (sample P n):=i.sub (integrable_const a)
  have ir:Integrable (fun x=>a-wildCDF ν (factorRadius A a) x) (sample P n):=(integrable_const a).sub j
  unfold correction Concentration.meanCDF
  rw [integral_sub il ir,
    integral_sub i (integrable_const _),integral_sub (integrable_const _) j,integral_const,
    measureReal_univ_eq_one,one_smul];ring

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 8. Local comparison on observed bands for the centered procedure -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
variable [NeZero p] {s t d l h:ℝ}
def band (l h:ℝ) (x:Rows n p):=obs h x-obs l x
def inc (ν:ProbabilityMeasure ℝ) (t a l h:ℝ) (x:Rows n p):=
  band l h x*(wildCDF ν t x-a)
theorem band_mem (lh:l≤h)(x:Rows n p):band l h x∈Icc (0:ℝ) 1:=
  ⟨sub_nonneg.mpr (obs_mono x lh),sub_le_iff_le_add.mpr
    ((obs_mem h x).2.trans (le_add_of_nonneg_right (obs_mem l x).1))⟩
omit [NeZero p] in
theorem band_int (P:RowLaw p)(n:ℕ)(l h:ℝ):
    Integrable (band l h) (sample P n):=(obs_int ..).1.sub (obs_int ..).1
theorem inc_int (P:RowLaw p)(n:ℕ)(ν:ProbabilityMeasure ℝ)(t l h:ℝ)(av:a∈Icc (0:ℝ) 1):
    Integrable (inc ν t a l h) (sample P n):=
  int_prod (band_int P n l h) ((wildCDF_measurable ν t).sub_const a)
    (fun x=>ScaleMix.unit_dist (wildCDF_mem ν t x) av)

def baseInc (ν:ProbabilityMeasure ℝ) (t a l h:ℝ) (x:Rows n p):=
  band l h x*(rawCDF ν t x-a)
theorem raw_integral (P:RowLaw p)(n:ℕ)(ν:ProbabilityMeasure ℝ)(t a l h:ℝ):
    Integrable (baseInc ν t a l h) (sample P n) ∧
    (∫x,baseInc ν t a l h x ∂sample P n) =
      localError P (cube h) a (rawCDF (n:=n) ν t) - localError P (cube l) a (rawCDF (n:=n) ν t):=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let g:=fun r (x:Rows n p)=>obs r x*(rawCDF ν t x-a)
  have i (r:ℝ):Integrable (g r) μ:=by
    have j:Integrable (rawCDF ν t) μ:=rawProb_int P ν n (cube_test p t)
    have m:Measurable (obs (n:=n) (p:=p) r):=
      (measurable_const.indicator (RowCoefficient.rectangleMeas (cube_rectangle r))).comp observed_m
    have e: g r=fun x=>(rawCDF ν t x-a)*obs r x:=funext (fun x=>mul_comm ..)
    rw [e]
    exact int_prod (j.sub (integrable_const a)) m
      (fun x=>(abs_of_nonneg (obs_mem r x).1).trans_le (obs_mem r x).2)
  have e: baseInc (p:=p) (n:=n) ν t a l h=fun x=>g h x-g l x:=by
    funext x;unfold baseInc band g;ring
  rw [e]
  exact ⟨(i h).sub (i l),integral_sub (i h) (i l)⟩

open OrdinaryWildThreeHalves.Move
theorem compare_one (P:RowLaw p)(A:Factor p)(ν:ProbabilityMeasure ℝ)
    {w z e:ℝ}(lh:l≤h) (wp:0≤w)
    (raw:∀t r,|localError P (cube r) (curve A t) (rawCDF (n:=n) ν t)|≤z)
    (osc:∀r:ℝ,|r-t|≤w→|curve A r-curve A t|≤d)
    (bad:((sample P n).prod (Gaussian.weights ν n)).real (miss (n:=n) (p:=p) t w)≤e):
    |∫x,inc ν t (curve A t) l h x ∂sample P n| ≤
      2*z+e+d*(∫x,band l h x ∂sample P n):=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  obtain ⟨o,oe⟩:=Gaussian.slice μ (Gaussian.weights ν n) _ (miss_meas (p:=p) t w)
  have oi:Integrable (outside ν t w) μ:=o
  have om:(∫x,outside ν t w x ∂μ)≤e:=oe.ge.trans bad
  let diag:=fun x:Rows n p=>outside ν t w x+d*band l h x
  have di:Integrable diag μ:=oi.add ((band_int P n l h).const_mul d)
  have dm:(∫x,diag x ∂μ)≤e+d*(∫x,band l h x ∂μ):=by
    unfold diag;rw [integral_add oi ((band_int P n l h).const_mul d),integral_const_mul]
    exact add_le_add om le_rfl
  have lim (r:ℝ):
      |∫x,baseInc ν r (curve A r) l h x ∂μ|≤2*z:=by
    rw [(raw_integral P n ν r (curve A r) l h).2,two_mul]
    exact (abs_sub ..).trans (add_le_add (raw r h) (raw r l))
  let u:=t+w;let v:=t-w
  let y:=inc ν t (curve A t) l h (n:=n) (p:=p)
  let f:=fun r=>baseInc (n:=n) (p:=p) ν r (curve A r) l h
  have yi:Integrable y μ:=inc_int P n ν t l h (curve_range A t)
  have fi(r:ℝ):Integrable (f r) μ:=(raw_integral P n ν r (curve A r) l h).1
  have hi(x:Rows n p): y x≤f u x+diag x ∧ f v x≤y x+diag x:=by
    have os:=abs_le.mp (osc u (by unfold u;simp [abs_of_nonneg wp]))
    have ot:=abs_le.mp (osc v (by unfold v;rw [show t-w-t= -w by ring,abs_neg,abs_of_nonneg wp]))
    have b:=band_mem lh x
    have e1:band l h x*outside ν t w x≤outside ν t w x:=
      mul_le_of_le_one_left measureReal_nonneg b.2
    have br:=bracket_raw ν t w x
    dsimp only [y,inc,f,baseInc,diag]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left br.1 b.1,e1,mul_le_mul_of_nonneg_left os.2 b.1]
    · linarith only [mul_le_mul_of_nonneg_left br.2 b.1,e1,mul_le_mul_of_nonneg_left ot.1 b.1]
  have up:=(integral_mono yi ((fi u).add di) (fun x=>(hi x).1))
  have lo:=(integral_mono (fi v) (yi.add di) (fun x=>(hi x).2))
  simp only [Pi.add_apply,integral_add (fi u) di,integral_add yi di] at up lo
  have l0: -(2*z)≤∫x,f v x ∂μ:=(abs_le.mp (lim v)).1
  have u0: (∫x,f u x ∂μ)≤2*z:=(abs_le.mp (lim u)).2
  change |∫x,y x ∂μ|≤2*z+e+d*(∫x,band l h x ∂μ)
  exact abs_le.mpr ⟨by linarith only [l0,lo,dm],by linarith only [u0,up,dm]⟩

open OrdinaryWildThreeHalves (logSize localGaussianSlope logSize_ge_one)

theorem mixed_band (par:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:RowLaw p)(A:Factor p),
      Data S M κ K b ρ n P → (∀i j,(∑k,A i k*A j k)=correl P i j) →
      ∀t,curve A t∈Icc η (1-η)→∀l h:ℝ,l≤h →
       |∫x,inc ν t (curve A t) l h x ∂sample P n| ≤
        C*(relaxed n p+√(relaxed n p)*(∫x,band l h x ∂sample P n)):=by
  obtain ⟨C,S,cp,sp,raw⟩:=signed_local par
  let H:=limitFactor M B η
  let J:=jointCap M K B η
  let W:=windowFactor M B η
  let L:=2*localGaussianSlope K (η/2)*W
  have ep:=par.eta_pos
  have eu:η<1:=by linarith [par.eta_lt]
  have kp:=par.lower.trans_le par.ordered
  have wt:=transfer_weight par.weights
  obtain ⟨w,wz⟩:=wt.2.2.exists
  have bp:0≤B:=(abs_nonneg _).trans wz
  have hp:0≤H:=by unfold H limitFactor denomSize; positivity
  have jp:0≤J:=by unfold J jointCap; linarith [spike_pos par.moment K B η]
  let Ω:=2*C+4*J+2*|L|+4*H
  refine ⟨Ω,S,by unfold Ω;positivity,sp,?_⟩
  intro n p hn hp' P A data fac t cent l h lh
  let r:=OrdinaryWildThreeHalves.rate n p
  have rn:0≤r:=by
    rw [show r=OrdinaryWildThreeHalves.rate n p from rfl,OrdinaryWildThreeHalves.rate]
    have z:=zero_lt_one.trans_le (logSize_ge_one n p);positivity
  have bgt:=budget n p
  have pos:0≤relaxed n p:=(relaxed_pos n p).le
  have bnd:0≤∫x,band l h x ∂sample P n:=integral_nonneg fun x=>(band_mem lh x).1
  by_cases small:H*r^2<1
  · obtain ⟨ng,ru,sm,dm,su⟩:=threshold small bp
    have bad:=joint_bound P ν A (design data) wt fac par.moment bp kp ep eu ng ru sm dm cent
    let u:=windowSize n p M B η
    have un:0≤u:=div_nonneg (mul_nonneg (window_pos par.moment bp η).le
      (zero_le_one.trans (logSize_ge_one n p))) (sqrt_nonneg _)
    have c:u*sqrt (logSize n p)=W*r:=window_eq
    have slope (z:ℝ)(near:|z-t|≤u):|curve A z-curve A t|≤L*r:=by
      have q:=absolute_slope P A (design data) fac kp ep eu cent un (c.trans_le su) near
      rw [c,←mul_assoc] at q
      exact q
    have basic(s y:ℝ):|localError P (cube y) (curve A s) (rawCDF (n:=n) ν s)|≤C*relaxed n p:=by
      have z:=raw n p P A data fac (cube y) (cube s) (cube_test p y) (cube_test p s)
      rw [G_eq A (cube_test p s)] at z;exact z
    apply (compare_one P A ν lh un basic slope bad).trans
    rw [mul_add,←mul_assoc Ω]
    apply add_le_add
    · change 2*(C*relaxed n p)+J*r^2≤Ω*relaxed n p
      unfold Ω
      have a:=mul_le_mul_of_nonneg_left bgt jp
      change J*r^2 ≤ J*(4*relaxed n p) at a
      linarith only [a,mul_nonneg (abs_nonneg L) pos,mul_nonneg hp pos]
    apply mul_le_mul_of_nonneg_right _ bnd
    have sr:r≤2*√(relaxed n p):=by
      apply (sq_le_sq₀ rn (by positivity)).mp
      rw [mul_pow,sq_sqrt pos];norm_num;exact bgt
    apply (mul_le_mul_of_nonneg_right (le_abs_self L) rn).trans
    apply (mul_le_mul_of_nonneg_left sr (abs_nonneg _)).trans
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    unfold Ω;linarith
  · letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
    have z: |∫x,inc ν t (curve A t) l h x ∂sample P n| ≤ 1:=by
      rw [←Real.norm_eq_abs]
      have g: (∫_x,(1:ℝ) ∂sample P n) = 1:=by simp
      refine le_trans ?_ g.le
      apply norm_integral_le_of_norm_le (integrable_const _)
      filter_upwards with x
      rw [Real.norm_eq_abs,inc,abs_mul,abs_of_nonneg (band_mem lh x).1]
      exact (mul_le_of_le_one_right (band_mem lh x).1
        (ScaleMix.unit_dist (wildCDF_mem ..) (curve_range ..))).trans (band_mem lh x).2
    apply z.trans
    refine le_trans (b:=Ω*relaxed n p) ?_
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (sqrt_nonneg _) bnd)) (by unfold Ω;positivity))
    have a:=mul_le_mul_of_nonneg_left bgt hp
    change H*r^2≤H*(4*relaxed n p) at a
    unfold Ω
    linarith only [not_lt.mp small,a,mul_nonneg cp.le pos,mul_nonneg jp pos,mul_nonneg (abs_nonneg L) pos]

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 9. Bracketing an integrated decision on a deterministic grid -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
variable {l h u v t:ℝ} {m:ℕ}
def area (l h:ℝ) (b:ℝ→ℝ):= ∫a in Icc l h,b a
def yes (_l _h:ℝ) (b:ℝ→ℝ) : Prop :=
  Measurable b ∧ ∀a, b a ∈ Icc (0:ℝ) 1

variable {b₁ b₂:ℝ→ℝ}
theorem yes.int (ok:yes l h b₁):Integrable b₁ (interval l h):=by
  apply int_Icc ok.1 (c:=1)
  intro t _;exact (abs_of_nonneg (ok.2 t).1).trans_le (ok.2 t).2
theorem yes.limits (ok:yes l h b₁) (lh:l<h):
    0≤area l h b₁ ∧ area l h b₁≤h-l:=by
  refine ⟨integral_nonneg fun t=>(ok.2 _).1,?_⟩
  apply (integral_mono ok.int (integrable_const (1:ℝ)) (fun t=>(ok.2 t).2)).trans_eq
  rw [interval,setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr lh.le),smul_eq_mul,mul_one]

theorem tails (lh:l<h) (t:ℝ):
    area l h (fun u=>1-stepAt t u)=h-box l h t:=by
  have eq:(fun u=>1-stepAt t u)=ᵐ[interval l h] move h (box l h t):=by
    filter_upwards [inside l h] with u hu
    dsimp only [move,stepAt]
    simp only [if_pos hu.2.le,box_iff hu]
  exact (integral_congr_ae eq).trans (mass (box_mem lh.le t) ⟨lh.le,le_rfl⟩)

def controls (l h y t:ℝ) (b:ℝ→ℝ) :=
  (y=1→∀u∈Ioo l h,t<u→b u=1) ∧ (y=0→∀u∈Ioo l h,u≤t→b u=0)

theorem endpoints (ok:yes l h b₁) (lh:l<h) {y:ℝ} (c:controls l h y t b₁):
    (y=1→h-box l h t≤area l h b₁) ∧ (y=0→area l h b₁≤h-box l h t):=by
  have i:Integrable (fun u=>1-stepAt t u) (interval l h):=(integrable_const _).sub (step_int ..)
  rw [←tails lh t]
  constructor
  · intro hy
    apply integral_mono_ae i ok.int
    filter_upwards [inside l h] with u hu
    by_cases z:u≤t
    · simpa [stepAt,z] using (ok.2 u).1
    simp [stepAt,z,c.1 hy u hu (lt_of_not_ge z)]
  intro hy
  apply integral_mono_ae ok.int i
  filter_upwards [inside l h] with u hu
  by_cases z:u≤t
  · simp [stepAt,z,c.2 hy u hu z]
  simpa [stepAt,z] using (ok.2 u).2

def node (l h:ℝ)(m i:ℕ):= l+i*((h-l)/(m:ℝ))
theorem origin (l h:ℝ)(m:ℕ):node l h m 0=l:=by simp[node]
theorem final_node (l h:ℝ)(mp:0<m):node l h m m=h:=by
  have _:0<(m:ℝ):=by exact_mod_cast mp
  unfold node;field_simp
theorem node_inc (lh:l<h) (mp:0<m):StrictMono (node l h m):=by
  intro i j ij;unfold node
  have _:0<(m:ℝ):=by exact_mod_cast mp
  have hh:=sub_pos.mpr lh
  gcongr
theorem node_member (lh:l<h) (mp:0<m) {i:ℕ} (hi:i≤m):node l h m i ∈ Icc l h:=by
  have g:=(node_inc lh mp).monotone
  exact ⟨(origin l h m).symm.trans_le (g (Nat.zero_le _)),(g hi).trans_eq (final_node l h mp)⟩

def net (z f:ℕ→ℝ) (l h:ℝ)(m j:ℕ):=
  ∑i∈Finset.range m, (z (i+1)-z i)*(f (i+j)-node l h m (i+j))

theorem scatter (lh:l<h) (mp:0<m) (g f:ℕ→ℝ)
    (mon:Monotone g) (mf:Monotone f) (binary:∀i,g i=0 ∨ g i=1)
    (ok:yes l h b₁)(ok':yes l h b₂)
    (y:∀i,i≤m→controls l h (g i) (f i) b₁)
    (z:∀i,i≤m→controls l h (g i) (node l h m i) b₂):
    let a:=area l h b₁-area l h b₂
    let e:=|f 0-l|+|f m-h|+(h-l)/m;
    -e-net g f l h m 1≤a ∧ a≤e-net g f l h m 0:=by
  intro a e
  let w:=fun i=>g (i+1)-g i
  have wn(i:ℕ):0≤w i:=sub_nonneg.mpr (mon (Nat.le_succ i))
  have ep:0≤(h-l)/(m:ℝ):=div_nonneg (sub_nonneg.mpr lh.le) (Nat.cast_nonneg _)
  have e1:|f 0-l|≤e:=by unfold e;linarith [abs_nonneg (f m-h)]
  have e2:|f m-h|≤e:=by unfold e;linarith [abs_nonneg (f 0-l)]
  have low(i:ℕ)(hi:i≤m):f i-|f m-h| ≤box l h (f i) ∧ box l h (f i)≤f i+|f 0-l|:=by
    unfold box
    refine ⟨le_max_of_le_right (le_min (sub_le_self _ (abs_nonneg _))
      (by linarith [mf hi,le_abs_self (f m-h)])),max_le ?_ ?_⟩
    · linarith [mf (Nat.zero_le i),neg_le_abs (f 0-l)]
    · exact (min_le_left ..).trans (le_add_of_nonneg_right (abs_nonneg _))
  have one(i:ℕ)(hi:i≤m):
      (g i=1→h-node l h m i≤area l h b₂)∧(g i=0→area l h b₂≤h-node l h m i):=by
    simpa only [box_fix (node_member lh mp hi)] using endpoints ok' lh (z i hi)
  have mid(i:ℕ)(hi:i∈Finset.range m):
      w i*(a+f (i+1)-node l h m (i+1)) ≥ w i*(-e) ∧
      w i*(a+f i-node l h m i) ≤ w i*e:=by
    have ii:i<m:=Finset.mem_range.mp hi
    by_cases zero:w i=0
    · simp [zero]
    have change1:g i=0 ∧ g (i+1)=1:=by
      have u:=lt_of_le_of_ne (wn i) (Ne.symm zero)
      unfold w at *
      rcases binary i with j|j <;>rcases binary (i+1) with k|k <;>
        constructor <;>first | assumption | linarith
    have step:node l h m (i+1)=node l h m i+(h-l)/m:=by unfold node;push_cast;ring
    have y₁:=(endpoints ok lh (y i ii.le)).2 change1.1
    have y₂:=(endpoints ok lh (y (i+1) ii)).1 change1.2
    have z₁:=(one i ii.le).2 change1.1
    have z₂:=(one (i+1) ii).1 change1.2
    constructor
    · apply mul_le_mul_of_nonneg_left _ (wn i)
      dsimp only [a,e];linarith only [y₂,z₁,(low (i+1) ii).2,step,abs_nonneg (f m-h)]
    · apply mul_le_mul_of_nonneg_left _ (wn i)
      dsimp only [a,e];linarith only [y₁,z₂,(low i ii.le).1,step,abs_nonneg (f 0-l)]
  have outer₁: -e*g 0≤a*g 0 ∧ a*g 0≤e*g 0:=by
    rcases binary 0 with g0|g0
    · simp [g0]
    have B:=(one 0 (Nat.zero_le _)).1 g0
    rw [origin] at B
    have C:=(endpoints ok lh (y 0 (Nat.zero_le _))).1 g0
    rw [g0,mul_one,mul_one,mul_one]
    dsimp only [a];constructor <;>linarith [(abs_le.mp (box_shrink (show l∈Icc l h from ⟨le_rfl,lh.le⟩) (f 0))).2,(ok.limits lh).2,(ok'.limits lh).2,abs_nonneg (f 0-l)]
  have outer₂: -e*(1-g m)≤a*(1-g m) ∧ a*(1-g m)≤e*(1-g m):=by
    rcases binary m with g0|g0
    · have B:=(one m le_rfl).2 g0
      rw [final_node l h mp] at B
      have C:=(endpoints ok lh (y m le_rfl)).2 g0
      simp only [g0,sub_zero,mul_one]
      dsimp only [a];constructor <;>linarith [(abs_le.mp (box_shrink (show h∈Icc l h from ⟨lh.le,le_rfl⟩) (f m))).1,(ok.limits lh).1,(ok'.limits lh).1,abs_nonneg (f m-h)]
    simp [g0]
  have sumw:∑i∈Finset.range m,w i=g m-g 0:=Finset.sum_range_sub g m
  have lo:=Finset.sum_le_sum (s:=Finset.range m) (fun i hi=>(mid i hi).1)
  have hi:=Finset.sum_le_sum (s:=Finset.range m) (fun i hi=>(mid i hi).2)
  have lin(j:ℕ):(∑i∈Finset.range m,w i*(a+f (i+j)-node l h m (i+j)))=
      (g m-g 0)*a+net g f l h m j:=by
    simp only [add_sub_assoc,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,sumw]
    rfl
  rw [lin 1,←Finset.sum_mul,sumw] at lo
  have h0:=lin 0
  simp only [Nat.add_zero] at h0
  rw [h0,←Finset.sum_mul,sumw] at hi
  constructor <;>linarith only [lo,hi,outer₁.1,outer₁.2,outer₂.1,outer₂.2]

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 10. The observed and bootstrap decisions on this grid -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
variable {l h:ℝ} {m:ℕ} [NeZero p] {A:Factor p}

def active (ν:ProbabilityMeasure ℝ) (l h:ℝ) (x:Rows n p) (a:ℝ):=
  obs (fitted ν (box l h a) x) x
def basic (A:Factor p)(l h:ℝ)(x:Rows n p)(a:ℝ):=obs (reference A l h a) x

theorem signal_joint {g:Rows n p × ℝ→ℝ} (gm:Measurable g):
    Measurable (fun z=>obs (g z) z.1):=by
  simp only [obs_eq]
  exact Measurable.ite (measurableSet_le
    (TwoRunLaws.absolute_max_measurable.comp measurable_fst) gm) measurable_const measurable_const

theorem active_joint (lp:0<l) (lh:l<h) (hu:h<1) (ac:(ν:Measure ℝ) ≪ volume):
    Measurable (Function.uncurry (active (n:=n) (p:=p) ν l h)):=by
  let g:=fun z:Rows n p × ℝ=> fitted ν (box l h z.2) z.1
  have gm:Measurable g:=by
    apply measurable_of_Iic
    intro r
    have e:g ⁻¹' Iic r={z:Rows n p × ℝ|box l h z.2≤wildCDF ν r z.1}:=by
      ext z
      have w:=box_mem lh.le z.2
      exact invert ac z.1 (lp.trans_le w.1) (w.2.trans_lt hu) r
    rw [e]
    exact measurableSet_le ((box_m ..).comp measurable_snd)
      ((wildCDF_measurable ν r).comp measurable_fst)
  exact signal_joint gm

theorem basic_joint (d:Window A l h):
    Measurable (Function.uncurry (basic (n:=n) A l h)):=
  signal_joint (g:=fun z:Rows n p × ℝ=>reference A l h z.2) (d.mono.measurable.comp measurable_snd)

theorem flags (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume)
    (x:Rows n p) (r:ℝ)(eq:reference A l h a=r):
    controls l h (obs r x) (wildCDF ν r x) (active ν l h x) ∧
    controls l h (obs r x) a (basic A l h x):=by
  have up (t:ℝ) (ht:r≤t) (b:obs r x=1):obs t x=1:=
    le_antisymm (obs_mem t x).2 (b.ge.trans (obs_mono x ht))
  have dn (t:ℝ) (ht:t≤r) (b:obs r x=0):obs t x=0:=
    le_antisymm ((obs_mono x ht).trans b.le) (obs_mem t x).1
  constructor
  · constructor
    · intro y u hu ht
      rw [active,box_fix (Ioo_subset_Icc_self hu)]
      apply up _ _ y
      exact (lt_of_not_ge (mt (invert ac x (d.pos.trans hu.1) (hu.2.trans d.high) r).mp
        (not_le.mpr ht))).le
    intro y u hu ht
    rw [active,box_fix (Ioo_subset_Icc_self hu)]
    exact dn _ ((invert ac x (d.pos.trans hu.1) (hu.2.trans d.high) r).mpr ht) y
  constructor
  · intro y u hu ht
    exact up _ (eq.ge.trans (d.mono ht.le)) y
  intro y u hu ht
  exact dn _ ((d.mono ht).trans eq.le) y

def point (A:Factor p) (l h:ℝ)(m i:ℕ):=reference A l h (node l h m i)
def response (ν:ProbabilityMeasure ℝ) (A:Factor p)(l h:ℝ) (x:Rows n p):=
  area l h (active ν l h x)-area l h (basic A l h x)
def tally (ν:ProbabilityMeasure ℝ) (A:Factor p)(l h:ℝ)(m j:ℕ) (x:Rows n p):=
  net (fun i=>obs (point A l h m i) x) (fun i=>wildCDF ν (point A l h m i) x) l h m j
def ends (ν:ProbabilityMeasure ℝ) (A:Factor p)(l h:ℝ)(m:ℕ) (x:Rows n p):=
  |percent ν A l h x l-l|+|percent ν A l h x h-h|+(h-l)/m

theorem bracket (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume) (mp:0<m) (x:Rows n p):
    -ends ν A l h m x-tally ν A l h m 1 x≤response ν A l h x ∧
    response ν A l h x≤ends ν A l h m x-tally ν A l h m 0 x:=by
  let w:=point A l h m
  let g:=fun i=>obs (w i) x
  let f:=fun i=>wildCDF ν (w i) x
  have wm:Monotone w:=d.mono.comp (node_inc d.ord mp).monotone
  have mg:Monotone g:=(obs_mono x).comp wm
  have mf:Monotone f:=(wildCDF_mono ν x).comp wm
  have bin(i:ℕ):g i=0 ∨ g i=1:=by dsimp[g];rw [obs_eq];split <;>simp
  have ansY:yes l h (active ν l h x):=⟨slice_m (active_joint d.pos d.ord d.high ac) x,
    fun t=>obs_mem _ _⟩
  have ansZ:yes l h (basic A l h x):=⟨slice_m (basic_joint d) x,fun t=>obs_mem _ _⟩
  have hit(i:ℕ):=flags (a:=node l h m i) d ac x (w i) rfl
  have z:=scatter d.ord mp g f mg mf bin ansY ansZ (fun i _=>(hit i).1) (fun i _=>(hit i).2)
  have e:|f 0-l|+|f m-h|+(h-l)/m=ends ν A l h m x:=by
    dsimp only [f,w,point,ends,percent]
    rw [origin,final_node l h mp]
  dsimp only at z
  rw [e] at z
  exact z

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 11. Summing the localized errors -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
variable {l h:ℝ} {m:ℕ} [NeZero p] {A:Factor p}

theorem tally_budget (P:RowLaw p)(ν:ProbabilityMeasure ℝ) (d:Window A l h)
    {C r:ℝ} (cp:0≤C)
    (localised:∀t,curve A t∈Icc l h→∀v w:ℝ,v≤w →
      |∫x,inc ν t (curve A t) v w x ∂sample P n| ≤
        C*(r+√r*(∫x,band v w x ∂sample P n)))
    (mp:0<m)(j:ℕ)(jj:j≤1):
    Integrable (tally ν A l h m j) (sample P n) ∧
    |∫x,tally ν A l h m j x ∂sample P n|≤C*(m*r+√r):=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let s:=node l h m
  let t:=point A l h m
  let f:=fun i=>inc (p:=p) (n:=n) ν (t (i+j)) (s (i+j)) (t i) (t (i+1))
  let w:=fun i=>band (p:=p) (n:=n) (t i) (t (i+1))
  have tm:Monotone t:=d.mono.comp (node_inc d.ord mp).monotone
  have good(i:ℕ)(hi:i∈Finset.range m): s (i+j)∈Icc l h ∧ curve A (t (i+j))=s (i+j):=by
    have v:=Finset.mem_range.mp hi
    have k:s (i+j)∈Icc l h:=node_member d.ord mp (by omega)
    exact ⟨k,(d.at_ref _).trans (box_fix k)⟩
  have fi(i:ℕ)(hi:i∈Finset.range m):Integrable (f i) μ:=by
    have u:=(good i hi).1
    exact inc_int P n ν _ _ _ ⟨d.pos.le.trans u.1,u.2.trans d.high.le⟩
  have wi(i:ℕ): Integrable (w i) μ:=band_int P n _ _
  have bd:(∑i∈Finset.range m,∫x,w i x ∂μ)≤1:=by
    rw [←integral_finset_sum _ (fun i _=>wi i)]
    refine (integral_mono (integrable_finset_sum _ (fun i _=>wi i)) (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
    intro x
    have eq:∑i∈Finset.range m,w i x=obs (t m) x-obs (t 0) x:=
      Finset.sum_range_sub (fun i=>obs (t i) x) m
    dsimp only
    rw [eq]
    linarith [(obs_mem (t m) x).2,(obs_mem (t 0) x).1]
  have test(i:ℕ)(hi:i∈Finset.range m):
      |∫x,f i x ∂μ|≤C*(r+√r*(∫x,w i x ∂μ)):=by
    obtain ⟨u,v⟩:=good i hi
    have k:=localised (t (i+j)) (by rw [v];exact u) _ _ (tm (Nat.le_succ i))
    rw [v] at k;exact k
  change Integrable (fun x=>∑i∈Finset.range m,f i x) μ ∧
    |∫x,(∑i∈Finset.range m,f i x) ∂μ|≤_
  refine ⟨integrable_finset_sum _ fi,?_⟩
  rw [integral_finset_sum _ fi]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum test).trans
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_right (sqrt_nonneg _) bd)) cp

theorem point_loss (P:RowLaw p)(ν:ProbabilityMeasure ℝ) {t u C r:ℝ} (rp:0<r)
    (mse:(∫x,errSq ν t u x ∂sample P n)≤C*r):
    Integrable (fun x=>|wildCDF ν t x-u|) (sample P n) ∧
    (∫x,|wildCDF ν t x-u| ∂sample P n)≤(1+C)*√r:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have si:=errSq_integrable μ ν t u
  have i:Integrable (fun x=>|wildCDF ν t x-u|) μ:=
    ((Concentration.good_int μ (wildCDF_measurable ν t) (wildCDF_mem ν t)).sub (integrable_const u)).abs
  have pos:=sqrt_pos.mpr rp
  refine ⟨i,?_⟩
  have z(x:Rows n p): |wildCDF ν t x-u|≤√r+errSq ν t u x/√r:=by
    rw [←sub_le_iff_le_add',le_div_iff₀ pos,errSq]
    nlinarith only [sq_nonneg (|wildCDF ν t x-u|-√r),sq_abs (wildCDF ν t x-u),
      sq_nonneg (wildCDF ν t x-u),sq_nonneg (√r)]
  have j:=(integrable_const (μ:=μ) (√r)).add (si.div_const (√r))
  refine le_trans (integral_mono i j z) ?_
  change (∫x,√r+errSq ν t u x/√r ∂μ)≤_
  rw [integral_add (integrable_const _) (si.div_const _),integral_div,integral_const,measureReal_univ_eq_one,one_smul]
  have eq: C*r/√r=C*√r:=by rw [div_eq_iff pos.ne',mul_assoc,←sq,sq_sqrt rp.le]
  rw [add_mul,one_mul]
  exact add_le_add le_rfl ((div_le_div_of_nonneg_right mse pos.le).trans_eq eq)

theorem end_budget (P:RowLaw p)(ν:ProbabilityMeasure ℝ) (d:Window A l h)
    {C r:ℝ} (rp:0<r)
    (mse:∀t,curve A t∈Icc l h→(∫x,errSq ν t (curve A t) x ∂sample P n)≤C*r)
    (m:ℕ):
    Integrable (ends ν A l h m) (sample P n) ∧
    (∫x,ends ν A l h m x ∂sample P n)≤2*(1+C)*√r+(h-l)/m:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let g:=fun (t:ℝ) (x:Rows n p)=>|percent ν A l h x t-t|
  have est(t:ℝ)(ht:t∈Icc l h): Integrable (g t) μ ∧ (∫x,g t x ∂μ)≤(1+C)*√r:=by
    have k:=mse (reference A l h t) (by rw [d.at_ref,box_fix ht];exact ht)
    rw [d.at_ref,box_fix ht] at k
    exact point_loss P ν rp k
  obtain ⟨il,pl⟩:=est l ⟨le_rfl,d.ord.le⟩
  obtain ⟨ih,ph⟩:=est h ⟨d.ord.le,le_rfl⟩
  have i:Integrable (fun x=>g l x+g h x) μ:=il.add ih
  refine ⟨i.add (integrable_const _),?_⟩
  change (∫x,g l x+g h x+(h-l)/m ∂μ)≤_
  rw [integral_add i (integrable_const _),integral_add il ih,integral_const,measureReal_univ_eq_one,one_smul]
  linarith

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 12. Signed coverage over every central interval -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
variable {l h:ℝ} {m:ℕ} [NeZero p] {A:Factor p}

theorem observed_comparison (P:RowLaw p) (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume)
    {c:ℝ} (cp:0≤c) (pop:∀t,|rectangleMass P n (cube t)-curve A t|≤c):
    Integrable (response ν A l h) (sample P n) ∧
    Integrable (signedError ν n P) (interval l h) ∧
    |(∫u in Icc l h, signedError ν n P u)-(∫x,response ν A l h x ∂sample P n)|≤c:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let g:=active (n:=n) (p:=p) ν l h
  let f:=basic (n:=n) A l h
  let v:=fun u=>∫x,g x u ∂μ
  let w:=fun u=>∫x,f x u ∂μ
  have gm:Measurable (Function.uncurry g):=active_joint d.pos d.ord d.high ac
  have fm:Measurable (Function.uncurry f):=basic_joint d
  have gi:Integrable (Function.uncurry g) (μ.prod (interval l h)):=by
    apply joint_int μ gm (C:=1)
    intro x t _
    have z:g x t∈Icc (0:ℝ) 1:=obs_mem _ _
    exact (abs_of_nonneg z.1).trans_le z.2
  have fi:Integrable (Function.uncurry f) (μ.prod (interval l h)):=by
    apply joint_int μ fm (C:=1)
    intro x t _
    have z:f x t∈Icc (0:ℝ) 1:=obs_mem _ _
    exact (abs_of_nonneg z.1).trans_le z.2
  have vi:Integrable v (interval l h):=gi.integral_prod_right
  have wi:Integrable w (interval l h):=fi.integral_prod_right
  have iu:Integrable (fun u:ℝ=>u) (interval l h):=continuous_id.integrableOn_Icc
  have vl: signedError ν n P =ᵐ[interval l h] (fun u=>v u-u):=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with u hu
    dsimp only [v,g,active,μ]
    rw [box_fix hu]
    simp only [←ans_eq]
    rw [(ans_int P ν (d.pos.trans_le hu.1) (hu.2.trans_lt d.high)).2,add_sub_cancel_right]
  have gr:Integrable (fun x=>∫u,g x u ∂interval l h) μ:=gi.integral_prod_left
  have fr:Integrable (fun x=>∫u,f x u ∂interval l h) μ:=fi.integral_prod_left
  refine ⟨gr.sub fr,(vi.sub iu).congr vl.symm,?_⟩
  have form:(∫x,response ν A l h x ∂μ)=(∫u,v u ∂interval l h)-(∫u,w u ∂interval l h):=by
    exact (integral_sub gr fr).trans (congrArg₂ (·-·) (integral_integral_swap gi) (integral_integral_swap fi))
  rw [integral_congr_ae vl,integral_sub vi iu,form,sub_sub_sub_cancel_left,
    ←integral_sub wi iu,←Real.norm_eq_abs]
  apply le_trans (b:=∫_u,c ∂interval l h)
  · apply norm_integral_le_of_norm_le (integrable_const _)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with u hu
    have j:=pop (reference A l h u)
    rw [d.at_ref,box_fix hu] at j
    dsimp only [w,f,basic,μ]
    rw [Real.norm_eq_abs,(obs_int P (reference A l h u)).2];exact j
  rw [interval,setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
  exact mul_le_of_le_one_left cp (max_le (by linarith [d.pos,d.high]) zero_le_one)

theorem optimise {r:ℝ} (rp:0<r) (ru:r≤1) (lu:h-l≤1):
    ∃m:ℕ,0<m ∧ (h-l)/m≤√r ∧ (m:ℝ)*r≤2*√r:=by
  have sr:=sqrt_pos.mpr rp
  have ss:=sq_sqrt rp.le
  let m:=⌈(√r)⁻¹⌉₊
  have mp:0<m:=Nat.ceil_pos.mpr (by positivity)
  have v:0<(m:ℝ):=by exact_mod_cast mp
  have lo:1≤√r*m:=by rw [mul_comm];exact (inv_le_iff_one_le_mul₀ sr).mp (Nat.le_ceil _)
  have vv:√r≤1:=by nlinarith
  refine ⟨m,mp,(div_le_iff₀ v).mpr (lu.trans lo),?_⟩
  have up:(m:ℝ)<(√r)⁻¹+1:=Nat.ceil_lt_add_one (by positivity)
  have g:=mul_le_mul_of_nonneg_right up.le sr.le
  rw [add_mul,inv_mul_cancel₀ sr.ne',one_mul] at g
  rw [show (m:ℝ)*r=(m*√r)*√r by rw [mul_assoc,←sq,ss]]
  apply mul_le_mul_of_nonneg_right _ sr.le;linarith

theorem response_mean (P:RowLaw p)(ν:ProbabilityMeasure ℝ)(d:Window A l h)
    (ac:(ν:Measure ℝ) ≪ volume) (ir:Integrable (response ν A l h) (sample P n))
    {r C J:ℝ} (rp:0<r)(ru:r≤1)(cp:0<C)
    (mse:∀t,curve A t∈Icc l h→(∫x,errSq ν t (curve A t) x ∂sample P n)≤J*r)
    (localised:∀t,curve A t∈Icc l h→∀v w:ℝ,v≤w →
       |∫x,inc ν t (curve A t) v w x ∂sample P n| ≤
        C*(r+√r*(∫x,band v w x ∂sample P n))):
    |∫x,response ν A l h x ∂sample P n|≤(2*(1+J)+1+3*C)*√r:=by
  obtain ⟨m,mp,a,b⟩:=optimise (l:=l) (h:=h) rp ru (by linarith [d.pos,d.high])
  obtain ⟨ei,em⟩:=end_budget P ν d rp mse m
  obtain ⟨ti,tz⟩:=tally_budget P ν d cp.le localised mp 0 (by decide)
  obtain ⟨si,sz⟩:=tally_budget P ν d cp.le localised mp 1 le_rfl
  have y:=integral_mono (ei.neg.sub si) ir (fun x=>(bracket d ac mp x).1)
  have z:=integral_mono ir (ei.sub ti) (fun x=>(bracket d ac mp x).2)
  simp only [Pi.sub_apply,Pi.neg_apply,integral_sub ei ti,integral_neg] at y z
  have k:Integrable (fun x=>-ends ν A l h m x) (sample P n):=ei.neg
  rw [integral_sub k si,integral_neg] at y
  apply abs_le.mpr
  constructor <;>linarith only [y,z,(abs_le.mp tz).1,(abs_le.mp sz).2,em,a,
    mul_le_mul_of_nonneg_left b cp.le]

/-- All n and p. The integral is signed. This is a bound on the
primitive of the original coverage error, uniform in both endpoints. -/
theorem coverage_intervals (par:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:RowLaw p),
      Data S M κ K b ρ n P →
      ∀l∈Icc η (1-η),∀h∈Icc η (1-η),l<h →
      Integrable (signedError ν n P) (interval l h) ∧
      |∫u in Icc l h,signedError ν n P u| ≤ C*√(relaxed n p):=by
  obtain ⟨C,S,cp,sp,mixed⟩:=mixed_band par
  obtain ⟨J,T,jp,_,ms⟩:=actual_mse par
  obtain ⟨D,U,dp,_,pop⟩:=deterministic_cube par.moment par.lower
    (par.lower.trans_le par.ordered) par.freq_pos par.gap_lo par.gap_hi
  let V:=D+(2*(1+J)+1+3*C)
  have vp:0<V:=by unfold V;positivity
  refine ⟨V+1,max S (max T U),by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P data l hl h hh lh
  obtain ⟨A,fac⟩:=Manuscript.exists_gaussian_factor P par.lower.le data.spectrum
  have d:=window_of_levels par.eta_pos P A data.std fac hl hh lh
  have av:=par.weights.1
  have rr:=relaxed_pos n p
  obtain ⟨ir,i,r⟩:=observed_comparison P d av (mul_nonneg dp.le rr.le)
    (pop n p P A (data.restrict ((le_max_right ..).trans (le_max_right ..))) fac)
  refine ⟨i,?_⟩
  by_cases small:relaxed n p≤1
  · have sub:Icc l h⊆Icc η (1-η):=Icc_subset_Icc hl.1 hh.2
    have f:=ms n p P A (data.restrict ((le_max_left ..).trans (le_max_right ..))) fac
    have g:=mixed n p P A (data.restrict (le_max_left ..)) fac
    have y:=response_mean P ν d av ir rr small cp
      (fun t ht=>f t (nested par.eta_pos (sub ht))) (fun t ht=>g t (sub ht))
    have t: relaxed n p≤√(relaxed n p):=le_sqrt_of_sq_le (by nlinarith)
    have a:=abs_sub_le (∫u in Icc l h,signedError ν n P u)
      (∫x,response ν A l h x ∂sample P n) 0
    simp only [sub_zero] at a
    unfold V
    linarith only [a,r,y,mul_le_mul_of_nonneg_left t dp.le,sqrt_nonneg (relaxed n p)]
  have z:1≤√(relaxed n p):=one_le_sqrt.mpr (not_le.mp small).le
  apply le_trans (b:=1)
  · rw [←Real.norm_eq_abs]
    apply le_trans (b:=∫_u,(1:ℝ) ∂interval l h)
    · apply norm_integral_le_of_norm_le (integrable_const _)
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs,signedError]
      letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
      have prob:coverage P (wildSingle (n:=n) ν .absolute) u∈Icc (0:ℝ) 1:=
        ⟨measureReal_nonneg,measureReal_le_one⟩
      exact ScaleMix.unit_dist prob ⟨d.pos.le.trans hu.1,hu.2.trans d.high.le⟩
    rw [interval,setIntegral_const,Real.volume_real_Icc,smul_eq_mul,mul_one]
    exact max_le (by linarith [d.high,d.pos]) zero_le_one
  exact z.trans (le_mul_of_one_le_left (sqrt_nonneg _) (by linarith))

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 13. Separating the effects of selection, centering and inversion -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
open Concentration (meanCDF rawMean good_int)
variable {l h:ℝ} [NeZero p] {A:Factor p}

def original (P:RowLaw p)(n:ℕ)(t:ℝ):=rectangleMass P n (cube t)
def fresh (P:RowLaw p)(n:ℕ)(ν:ProbabilityMeasure ℝ)(a:ℝ):=
  ∫x,original P n (fitted ν a x) ∂sample P n
def selection (P:RowLaw p)(n:ℕ)(ν:ProbabilityMeasure ℝ)(a:ℝ):=
  coverage P (wildSingle (n:=n) ν .absolute) a-fresh P n ν a
def centering (P:RowLaw p)(n:ℕ)(ν:ProbabilityMeasure ℝ)(A:Factor p)(a:ℝ):=
  meanCDF ν n P (factorRadius A a)-rawMean ν P n (factorRadius A a)
def remainder (P:RowLaw p)(n:ℕ)(ν:ProbabilityMeasure ℝ)(A:Factor p)(a:ℝ):=
  signedError ν n P a-selection P n ν a+centering P n ν A a

omit [NeZero p] in
theorem original_mono (P:RowLaw p)(n:ℕ):Monotone (original P n):=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  intro s t st
  change (sample P n).real {x|(fun j=>component x j)∈cube s}≤
    (sample P n).real {x|(fun j=>component x j)∈cube t}
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx j
  exact (hx j).trans st

omit [NeZero p] in
theorem original_range (P:RowLaw p)(n:ℕ)(t:ℝ):original P n t ∈ Icc (0:ℝ) 1:=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  exact ⟨measureReal_nonneg (μ:=sample P n),measureReal_le_one (μ:=sample P n)⟩

theorem fresh_gauss (P:RowLaw p) (ν:ProbabilityMeasure ℝ)(A:Factor p)
    (ap:0<a)(au:a<1) {c:ℝ} (pop:∀t,|rectangleMass P n (cube t)-curve A t|≤c):
    |fresh P n ν a-(∫x,content ν A a x ∂sample P n)|≤c:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have m:=fitted_measurable (n:=n) (p:=p) ν ap au
  have l:=good_int μ ((original_mono P n).measurable.comp m) (fun x=>original_range P n _)
  have r:=good_int μ ((curve_mono A).measurable.comp m) (fun x=>curve_range A _)
  have q:Integrable (fun x=>original P n (fitted ν a x)) (sample P n):=l
  have t:Integrable (content ν A a) (sample P n):=r
  unfold fresh
  rw [←integral_sub q t,←Real.norm_eq_abs]
  refine le_trans (b:=∫_x,c ∂μ) ?_ (by simp)
  apply norm_integral_le_of_norm_le (integrable_const _)
  filter_upwards with x
  rw [Real.norm_eq_abs];exact pop _

omit [NeZero p] in
theorem raw_monotone (P:RowLaw p)(ν:ProbabilityMeasure ℝ) (n:ℕ):
    Monotone (rawMean ν P n):=by
  intro s t st
  have i(r:ℝ):Integrable (rawCDF ν r) (sample P n):=rawProb_int P ν n (cube_test p r)
  apply integral_mono (i s) (i t)
  intro x
  apply measureReal_mono (μ:=Gaussian.weights ν n) _ (measure_ne_top _ _)
  intro w hw j
  exact (hw j).trans st

def residual (P:RowLaw p)(n:ℕ)(ν:ProbabilityMeasure ℝ)(A:Factor p)(a:ℝ):=
   (fresh P n ν a-(∫x,content ν A a x ∂sample P n))+
     (a-rawMean ν P n (factorRadius A a))

theorem residual_meas (P:RowLaw p) (n:ℕ) (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume):
    Measurable (fun a=>residual P n ν A (box l h a)):=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have fm:Monotone (fun a=>fresh P n ν (box l h a)):=by
    intro s t le
    have i(r:ℝ):Integrable (fun x=>original P n (fitted ν (box l h r) x)) μ:=by
      have k:=box_mem d.ord.le r
      exact good_int μ ((original_mono P n).measurable.comp
        (fitted_measurable ν (d.pos.trans_le k.1) (k.2.trans_lt d.high))) (fun x=>original_range P n _)
    apply integral_mono (i s) (i t)
    intro x
    apply original_mono P n
    have sm:=box_mem d.ord.le s
    have tm:=box_mem d.ord.le t
    exact (invert ac x (d.pos.trans_le sm.1) (sm.2.trans_lt d.high) _).mpr
      ((box_mono l h le).trans ((invert ac x (d.pos.trans_le tm.1) (tm.2.trans_lt d.high) _).mp le_rfl))
  have qm:Monotone (fun a=>∫x,inverse ν A l h x a ∂μ):=by
    intro s t le
    have i(r:ℝ):Integrable (fun x:Rows n p=>inverse ν A l h x r) μ:=by
      have k:=box_mem d.ord.le r
      exact good_int μ ((curve_mono A).measurable.comp
        (fitted_measurable ν (d.pos.trans_le k.1) (k.2.trans_lt d.high))) (fun x=>curve_range A _)
    exact integral_mono (i s) (i t) (fun x=>d.order ac x le)
  exact (fm.measurable.sub qm.measurable).add
    ((box_m l h).sub ((raw_monotone P ν n).measurable.comp d.mono.measurable))

theorem split_error (P:RowLaw p)(ν:ProbabilityMeasure ℝ)(A:Factor p)(n:ℕ)(ap:0<a)(au:a<1):
    remainder P n ν A a=(∫x,correction ν A a x ∂sample P n)+residual P n ν A a:=by
  rw [at_level P A ν n ap au]
  unfold remainder selection centering residual signedError
  ring

theorem pointwise_remainder (par:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:RowLaw p)(A:Factor p),
      Data S M κ K b ρ n P → (∀i j,(∑k,A i k*A j k)=correl P i j) →
      ∀a∈Icc η (1-η), |residual P n ν A a|≤C*relaxed n p:=by
  obtain ⟨C,S,cp,sp,raw⟩:=before_centering par
  obtain ⟨D,U,dp,_,pop⟩:=deterministic_cube par.moment par.lower
    (par.lower.trans_le par.ordered) par.freq_pos par.gap_lo par.gap_hi
  refine ⟨D+C,max S U,add_pos dp cp,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P A data fac a ha
  have q:=raw n p P A (data.restrict (le_max_left ..)) fac (factorRadius A a)
  have r:=q.1
  have hit:curve A (factorRadius A a)=a:=reference_level P A data.std fac par.eta_pos ha
  rw [hit,abs_sub_comm] at r
  have u:=fresh_gauss P ν A (par.eta_pos.trans_le ha.1) (by linarith [ha.2,par.eta_pos])
    (pop n p P A (data.restrict (le_max_right ..)) fac)
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add u r)

theorem integrated_remainder (par:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:RowLaw p)(A:Factor p),
      Data S M κ K b ρ n P → (∀i j,(∑k,A i k*A j k)=correl P i j) →
      ∀l∈Icc η (1-η),∀h∈Icc η (1-η),l<h →
       Integrable (remainder P n ν A) (interval l h) ∧
       |∫u in Icc l h,remainder P n ν A u| ≤ C*rate n p:=by
  obtain ⟨D,S,dp,sp,H⟩:=signed_intervals par
  obtain ⟨C,T,cp,_,R⟩:=pointwise_remainder par
  refine ⟨D+C,max S T,add_pos dp cp,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P A data fac l hl h hh lh
  have d:=window_of_levels par.eta_pos P A data.std fac hl hh lh
  have ac:=par.weights.1
  have em:=(interchanged (n:=n) P d ac).trans
    (H n p P A (data.restrict (le_max_left ..)) fac l hl h hh lh)
  have ei:=(joint_terms (n:=n) P d ac).2.1
  let r:=fun u=>residual P n ν A (box l h u)
  let j:=fun u=>∫x,correction ν A u x ∂sample P n
  have bound(u:ℝ): |r u|≤C*relaxed n p:=by
    have q:=box_mem lh.le u
    exact R n p P A (data.restrict (le_max_right ..)) fac _ ⟨hl.1.trans q.1,q.2.trans hh.2⟩
  have ri:Integrable r (interval l h):=int_Icc (residual_meas P n d ac) (fun u _=>bound u)
  have eq:remainder P n ν A =ᵐ[interval l h] (fun u=>j u+r u):=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with u hu
    unfold r j
    rw [box_fix hu,split_error P ν A n (d.pos.trans_le hu.1) (hu.2.trans_lt d.high)]
  have rn:0≤relaxed n p:=(relaxed_pos n p).le
  have ub: |∫u in Icc l h,r u|≤C*rate n p:=by
    rw [←Real.norm_eq_abs]
    refine le_trans (b:=∫_u,C*relaxed n p ∂interval l h) ?_ ?_
    · apply norm_integral_le_of_norm_le (integrable_const _)
      exact ae_of_all _ (fun u=>(Real.norm_eq_abs _).trans_le (bound u))
    rw [interval,setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
    apply (mul_le_of_le_one_left (mul_nonneg cp.le rn)
      (max_le (by linarith [d.high,d.pos]) zero_le_one)).trans
    apply mul_le_mul_of_nonneg_left _ cp.le
    exact le_mul_of_one_le_left rn (one_le_sqrt.mpr (by linarith [log_natCast_nonneg n]))
  have ij:Integrable j (interval l h):=ei
  refine ⟨(ij.add ri).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_add ij ri,add_mul]
  exact (abs_add_le ..).trans (add_le_add em ub)

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 14. Deterministic weighted bound -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
variable {l h:ℝ} {w f:ℝ→ℝ}
structure Weight (l h:ℝ) (w:ℝ→ℝ):Prop where
  meas:Measurable w
  size:∀u, |w u|≤1
  low:w l=0
  high:w h=0
  lip:∀s t, |w s-w t|≤|s-t|

theorem Weight.discard (d:Weight l h w) {u:ℝ} (hu:u∈Icc l h)(x:ℝ):
    |w u*(x-box l h x)|≤(x-u)^2:=by
  rw [abs_mul]
  by_cases a:x<l
  · have w0:=d.lip u l
    rw [d.low,sub_zero,abs_of_nonneg (sub_nonneg.mpr hu.1)] at w0
    rw [box,min_eq_left (a.le.trans (hu.1.trans hu.2)),max_eq_left a.le,
      abs_of_nonpos (sub_nonpos.mpr a.le),←sq_abs,abs_of_nonpos (sub_nonpos.mpr (a.le.trans hu.1)),sq]
    exact mul_le_mul (by linarith) (by linarith [hu.1]) (by linarith) (by linarith [hu.1])
  by_cases b:h<x
  · have w0:=d.lip u h
    rw [d.high,sub_zero,abs_of_nonpos (sub_nonpos.mpr hu.2)] at w0
    rw [box,min_eq_right b.le,max_eq_right (hu.1.trans hu.2),abs_of_nonneg (sub_nonneg.mpr b.le),sq]
    exact mul_le_mul (by linarith) (by linarith [hu.2]) (by linarith) (by linarith [hu.2])
  rw [box_fix (show x∈Icc l h from ⟨not_lt.mp a,not_lt.mp b⟩),sub_self,abs_zero,mul_zero]
  exact sq_nonneg _

theorem Weight.reduce (d:Weight l h w) (lp:0<l)(hu:h<1)(fm:Measurable f)
    (ran:∀u,f u∈Icc (0:ℝ) 1):
    Integrable (fun u=>w u*(f u-u)) (interval l h) ∧
    Integrable (fun u=>w u*(box l h (f u)-u)) (interval l h) ∧
    |(∫u in Icc l h,w u*(f u-u))-(∫u in Icc l h,w u*(box l h (f u)-u))| ≤
      ∫u in Icc l h,(f u-u)^2:=by
  have j(u:ℝ)(mu:u∈Icc l h):|f u-u|≤1:=
    ScaleMix.unit_dist (ran _) ⟨lp.le.trans mu.1,mu.2.trans hu.le⟩
  have a:=int_Icc (l:=l) (h:=h) (d.meas.mul (fm.sub measurable_id')) (c:=1)
    (fun u mu=>by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (d.size _)).trans (j u mu))
  have b:=int_Icc (l:=l) (h:=h) (d.meas.mul (((box_m ..).comp fm).sub measurable_id')) (c:=1)
    (fun u mu=>by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (d.size _)).trans ((box_shrink mu _).trans (j u mu)))
  have si:Integrable (fun u=>(f u-u)^2) (interval l h):=by
    apply int_Icc ((fm.sub measurable_id').pow_const 2) (c:=1^2)
    intro u ut
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (j u ut) _
  simp only [Function.comp_apply] at b
  refine ⟨a,b,?_⟩
  rw [←integral_sub a b,←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le si
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with u ut
  rw [Real.norm_eq_abs,←mul_sub,sub_sub_sub_cancel_right]
  exact d.discard ut _

variable [NeZero p] {A:Factor p}
theorem weighted_path (d:Window A l h)(ac:(ν:Measure ℝ) ≪ volume)
    (test:Weight l h w) (x:Rows n p):
    let f:=percent ν A l h x
    let q:=inverse ν A l h x
    |∫u in Icc l h,w u*turn ν A l h x u|≤
      (∫u in Icc l h,(q u-u)^2)+2*(∫u in Icc l h,(f u-u)^2):=by
  intro f q
  have fm:Monotone f:=(wildCDF_mono ν x).comp d.mono
  have qm:Monotone q:=d.order ac x
  obtain ⟨fi,_,fe⟩:=test.reduce d.pos d.high fm.measurable (fun t=>wildCDF_mem ν (reference A l h t) x)
  obtain ⟨qi,_,qe⟩:=test.reduce d.pos d.high qm.measurable
    (fun u=>curve_range A (fitted ν (box l h u) x))
  have z:=(reciprocal d ac x).loss test.meas (fun u _=>test.size u) (L:=1)
    (fun t _ u _=>by rw [one_mul];exact test.lip _ _)
  have eq(u:ℝ):w u*turn ν A l h x u=w u*(q u-u)+w u*(f u-u):=by dsimp [turn,q,f];ring
  simp_rw [eq];rw [integral_add qi fi]
  change |(∫u in Icc l h,w u*(box l h (q u)-u))-(∫u in Icc l h,w u*(u-box l h (f u)))|≤
    (1/2)*(∫u in Icc l h,(box l h (f u)-u)^2) at z
  have e(u:ℝ):w u*(u-box l h (f u))= -(w u*(box l h (f u)-u)):=by ring
  simp_rw [e] at z
  rw [integral_neg] at z
  have b:(∫u in Icc l h,(box l h (f u)-u)^2)≤∫u in Icc l h,(f u-u)^2:=
    (reciprocal d ac x).energy.ge.trans (rounded d ac x)
  have b0:0≤∫u in Icc l h,(f u-u)^2:=integral_nonneg (fun _=>sq_nonneg _)
  apply abs_le.mpr
  constructor <;>linarith only [(abs_le.mp fe).1,(abs_le.mp fe).2,(abs_le.mp qe).1,
    (abs_le.mp qe).2,(abs_le.mp z).1,(abs_le.mp z).2,b,b0]

end SelfNormalized.WildCube.Quantile
end
end

/-! ## 15. Weighted expansion for the original data class -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Quantile
open Experiments Specification EmpiricalCube Gaussian Replica Observed ShortBand RankFit
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1200000
variable {l h:ℝ} [NeZero p] {A:Factor p}
theorem averaged (P:RowLaw p) (d:Window A l h) (ac:(ν:Measure ℝ) ≪ volume)
    {w:ℝ→ℝ} (wt:Weight l h w) {J F:ℝ} (Fp:0≤F)
    (mse:∀t,curve A t∈Icc l h→(∫x,errSq ν t (curve A t) x ∂sample P n)≤F)
    (sq:(∫u in Icc l h,(∫x,(content ν A u x-u)^2 ∂sample P n)) ≤ J):
    Integrable (fun u=>w u*(∫x,correction ν A u x ∂sample P n)) (interval l h) ∧
    |∫u in Icc l h,w u*(∫x,correction ν A u x ∂sample P n)|≤J+2*F:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let f:=percent (n:=n) ν A l h
  let q:=inverse (n:=n) ν A l h
  let z:=fun (x:Rows n p) (u:ℝ)=>w u*turn ν A l h x u
  have qi:=square_int μ (g:=q) (inverse_joint d ac)
    (fun x u=>curve_range A (fitted ν (box l h u) x)) d.pos d.high
  have fi:=square_int μ (g:=f) (percent_joint d ν)
    (fun x t=>wildCDF_mem ν (reference A l h t) x) d.pos d.high
  have zi:Integrable (Function.uncurry z) (μ.prod (interval l h)):=by
    have b:=int_prod (turn_int (n:=n) P d ac) (wt.meas.comp measurable_snd)
      (fun x=>wt.size x.2)
    simp only [Function.comp_apply] at b
    have id:Function.uncurry z=fun x:Rows n p × ℝ=>Function.uncurry (turn ν A l h) x*w x.2:=
      funext (fun x=>mul_comm ..)
    rw [id];exact b
  have ze: (fun u=>∫x,z x u ∂μ) =ᵐ[interval l h] (fun u=>w u*(∫x,correction ν A u x ∂μ)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with u hu
    simp only [z,turn_eq ν A _ hu,integral_const_mul]
  refine ⟨zi.integral_prod_right.congr ze,?_⟩
  rw [←integral_congr_ae ze,←integral_integral_swap zi,←Real.norm_eq_abs]
  let xq:=fun x=>∫u in Icc l h,(q x u-u)^2
  let xf:=fun x=>∫u in Icc l h,(f x u-u)^2
  have iq:Integrable xq μ:=qi.integral_prod_left
  have iF:Integrable xf μ:=fi.integral_prod_left
  refine le_trans (b:=∫x,xq x+2*xf x ∂μ) ?_ ?_
  · apply norm_integral_le_of_norm_le (iq.add (iF.const_mul 2))
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact weighted_path d ac wt x
  rw [integral_add iq (iF.const_mul _),integral_const_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (square_side d P ν Fp mse) (by norm_num))
  unfold xq
  rw [integral_integral_swap qi]
  refine le_trans (le_of_eq ?_) sq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc l h) measurableSet_Icc] with u hu
  simp only [q,inverse,box_fix hu,μ]

theorem weighted_expansion (par:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:RowLaw p)(A:Factor p),
      Data S M κ K b ρ n P → (∀i j,(∑k,A i k*A j k)=correl P i j) →
      ∀w:ℝ→ℝ,Weight η (1-η) w →
       Integrable (fun a=>w a*remainder P n ν A a) (interval η (1-η)) ∧
       |∫a in Icc η (1-η),w a*remainder P n ν A a|≤C*relaxed n p:=by
  obtain ⟨J,S,jp,sp,Q⟩:=integrated_square par
  obtain ⟨F,T,fp,_,E⟩:=actual_mse par
  obtain ⟨C,U,cp,_,H⟩:=pointwise_remainder par
  refine ⟨J+2*F+C,max S (max T U),by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P A data fac w wt
  have ep:=par.eta_pos
  have lt:η<1-η:=by linarith [par.eta_lt]
  have d:=window_of_levels ep P A data.std fac (l:=η) (h:=1-η) ⟨le_rfl,lt.le⟩ ⟨lt.le,le_rfl⟩ lt
  have ac:=par.weights.1
  have yr:=Q n p P A (data.restrict (le_max_left ..)) fac
  have rp:=(relaxed_pos n p).le
  have mse:=E n p P A (data.restrict ((le_max_left ..).trans (le_max_right ..))) fac
  obtain ⟨vi,vb⟩:=averaged P d ac wt (mul_nonneg fp.le rp) (fun t ht=>mse t (nested ep ht)) yr
  let r:=fun u=>w u*residual P n ν A (box η (1-η) u)
  let v:=fun u=>w u*(∫x,correction ν A u x ∂sample P n)
  have bd(u:ℝ):|r u|≤C*relaxed n p:=by
    unfold r;rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (wt.size _)).trans
    exact H n p P A (data.restrict ((le_max_right ..).trans (le_max_right ..))) fac _ (box_mem lt.le _)
  have ri:Integrable r (interval η (1-η)):=
    int_Icc (wt.meas.mul (residual_meas P n d ac)) (fun u _=>bd u)
  have id:(fun u=>w u*remainder P n ν A u)=ᵐ[interval η (1-η)] (fun u=>v u+r u):=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc η (1-η)) measurableSet_Icc] with u hu
    unfold v r
    rw [box_fix hu,split_error P ν A n (d.pos.trans_le hu.1) (hu.2.trans_lt d.high),mul_add]
  have rb:|∫u in Icc η (1-η),r u|≤C*relaxed n p:=by
    rw [←Real.norm_eq_abs]
    apply le_trans (b:=∫_u,C*relaxed n p ∂interval η (1-η))
    · apply norm_integral_le_of_norm_le (integrable_const _)
      exact ae_of_all _ (fun u=>(Real.norm_eq_abs _).trans_le (bd u))
    rw [interval,setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
    exact mul_le_of_le_one_left (mul_nonneg cp.le rp) (max_le (by linarith) zero_le_one)
  change Integrable v (interval η (1-η)) at vi
  refine ⟨(vi.add ri).congr id.symm,?_⟩
  rw [integral_congr_ae id,integral_add vi ri]
  exact (abs_add_le ..).trans ((add_le_add vb rb).trans_eq (by ring))

end SelfNormalized.WildCube.Quantile
end
end
