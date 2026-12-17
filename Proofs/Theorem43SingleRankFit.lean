import Theorem43SingleScales

/-!
# Ordinary single wild bootstrap for the maximum of absolute self-normalized sums

This file uses the exact left quantile, centered rows, common scalar row weights
and denominators recomputed from the resampled observations. The raw multiplier
law occurs only inside the analysis of the centering error.

The main namespace is SelfNormalized.WildCube.RankFit.
* fixed_radii bounds the signed error by explicit terms at fixed radii.
* annular_sandwich retains the signs of the two endpoint contributions.
  Its remainder has order relaxed n p on the whole data class.
* smooth_rate and relaxed_of_windows give sufficient conditions in terms
  of interpolation of the observed and multiplier subprobabilities.
* relaxed_of_finite needs the signed comparison FiniteComparison.

The extra hypotheses of the last three results are not proved here for
arbitrary Data. No unrestricted Theorem43Single is declared.
-/

/-! ## 1. Deterministic Gaussian probability grid and missed levels -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
open scoped Classical

abbrev Factor (p:ℕ):=Matrix (Fin p) (Fin p) ℝ
def step (n:ℕ) (η:ℝ):=η/n
def offset (n:ℕ) (η:ℝ) (i:ℕ):=i*step n η-η/2
def zeroAt (A:Factor p) (a:ℝ):=factorRadius A a
def radius (n:ℕ) (A:Factor p) (η a:ℝ) (i:ℕ):=factorRadius A (a+offset n η i)
def Correct (n:ℕ) (A:Factor p) (η a:ℝ) : Prop :=
  curve A (zeroAt A a)=a ∧ ∀ i≤n,curve A (radius n A η a i)=a+offset n η i

theorem first (η:ℝ)(n:ℕ):offset n η 0= -(η/2):=by simp [offset]
theorem last (η:ℝ)(n:ℕ)[NeZero n]:offset n η n=η/2:=by
  have hn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  unfold offset step;field_simp;ring
theorem next (η:ℝ)(n i:ℕ):offset n η (i+1)=offset n η i+step n η:=by
  simp only [offset,Nat.cast_add,Nat.cast_one];ring
theorem jump (ep:0<η)(n:ℕ)[NeZero n]:0<step n η:=by
  have hn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  unfold step;positivity

theorem correct [NeZero p][NeZero n] (P:RowLaw p) (A:Factor p) (std:standardRows P)
    (fac:∀ i j,(∑ l,A i l*A j l)=correl P i j) (ep:0<η)(ha:a∈Icc η (1-η)):
    Correct n A η a:=by
  refine ⟨reference_level P A std fac ep ha,?_⟩
  intro i hi
  have lo: -(η/2)≤offset n η i:=by
    unfold offset; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (jump ep n).le]
  have hu: offset n η i≤η/2:=by
    have e:=last η n
    unfold offset at *
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (jump ep n).le]
  exact reference_level P A std fac (half_pos ep)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩

theorem radii [NeZero n] {A:Factor p} (ok:Correct n A η a) (ep:0<η)
    {i:ℕ} (hi:i<n):radius n A η a i ≤ radius n A η a (i+1):=by
  by_contra! g
  have u:=curve_mono A g.le
  rw [ok.2 (i+1) hi,ok.2 i hi.le,next] at u
  linarith [jump ep n]

variable [NeZero p]
def leftOf (ν:ProbabilityMeasure ℝ) (A:Factor p) (η a:ℝ) (i:ℕ)(x:Rows n p):ℝ:=
  if wildCDF ν (radius n A η a i) x<a then 1 else 0
def mark (ν:ProbabilityMeasure ℝ) (A:Factor p) (η a:ℝ) (i:ℕ)(x:Rows n p):ℝ:=
  leftOf ν A η a i x-leftOf ν A η a (i+1) x

theorem mark_m (ν:ProbabilityMeasure ℝ) (A:Factor p) (η a:ℝ) (i:ℕ):
    Measurable (mark (n:=n) ν A η a i):=by
  have m (k:ℕ):Measurable (leftOf (n:=n) ν A η a k):=
    Measurable.ite (measurableSet_lt (wildCDF_measurable ν _) measurable_const)
      measurable_const measurable_const
  exact (m i).sub (m (i+1))

theorem mark_cases [NeZero n] {A:Factor p} (ok:Correct n A η a) (ep:0<η)
    {i:ℕ} (hi:i<n) (ν:ProbabilityMeasure ℝ) (x:Rows n p):
    mark ν A η a i x=0 ∨ (mark ν A η a i x=1 ∧
      wildCDF ν (radius n A η a i) x<a ∧ a≤wildCDF ν (radius n A η a (i+1)) x):=by
  have mo:=wildCDF_mono ν x (radii ok ep hi)
  unfold mark leftOf
  by_cases u:wildCDF ν (radius n A η a i) x<a
  · by_cases v:wildCDF ν (radius n A η a (i+1)) x<a
    · left;simp [v,u]
    · right;exact ⟨by simp [u,v],u,le_of_not_gt v⟩
  left; simp [u,not_lt.mpr ((le_of_not_gt u).trans mo)]

def missing (ν:ProbabilityMeasure ℝ) (A:Factor p) (η a:ℝ) (x:Rows n p):ℝ:=
  1-∑i∈Finset.range n, mark ν A η a i x

def edgeCost (ν:ProbabilityMeasure ℝ) (A:Factor p) (η a:ℝ) (x:Rows n p):ℝ:=
  errSq ν (radius n A η a 0) (a-η/2) x+errSq ν (radius n A η a n) (a+η/2) x

theorem missing_control [NeZero n] {A:Factor p} (ok:Correct n A η a) (ep:0<η)
    (ν:ProbabilityMeasure ℝ) (x:Rows n p):
    0≤missing ν A η a x ∧ (η/2)^2*missing ν A η a x ≤ edgeCost ν A η a x:=by
  unfold missing mark
  rw [Finset.sum_range_sub' (fun k=>leftOf ν A η a k x)]
  unfold leftOf edgeCost errSq
  have hp:=half_pos ep
  set u:=wildCDF ν (radius n A η a 0) x
  set v:=wildCDF ν (radius n A η a n) x
  have mo:u≤v:=by
    apply wildCDF_mono
    by_contra! g
    have y:=curve_mono A g.le
    rw [ok.2 n le_rfl,ok.2 0 (Nat.zero_le _),first,last] at y
    linarith
  by_cases c:u<a
  · by_cases d:v<a
    · simp only [if_pos c,if_pos d];constructor
      · norm_num
      · nlinarith [sq_nonneg (u-(a-η/2)),sq_nonneg (a-v)]
    · simp only [if_pos c,if_neg d,sub_zero,sub_self,mul_zero]
      exact ⟨le_rfl,add_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  have d:=le_of_not_gt c
  simp only [if_neg c,if_neg (not_lt.mpr (d.trans mo))]
  constructor
  · norm_num
  · nlinarith [sq_nonneg (v-(a+η/2)),sq_nonneg (u-a)]

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 2. The observed root, the ordinary procedure and linear probes -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
open scoped Classical
variable [NeZero p]
def obs (t:ℝ) (x:Rows n p):ℝ:=flag (cube t) x
def ans (ν:ProbabilityMeasure ℝ) (a:ℝ) (x:Rows n p):ℝ:=
  {x:Rows n p|wildSingle ν .absolute x a}.indicator (fun _=>1) x

theorem obs_eq (t:ℝ)(x:Rows n p):
    obs t x=if maximum .absolute x≤t then 1 else 0:=by
  have q:observed x∈cube t ↔ maximum .absolute x≤t:=by
    simp only [observed,cube,mem_setOf_eq,maximum_le_iff,coordScore]
  unfold obs flag
  by_cases h:maximum .absolute x≤t
  · rw [indicator_of_mem (q.mpr h),if_pos h]
  rw [indicator_of_not_mem (mt q.mp h),if_neg h]

theorem ans_eq (ν:ProbabilityMeasure ℝ)(a:ℝ)(x:Rows n p):
    ans ν a x=obs (fitted ν a x) x:=by
  rw [obs_eq,ans,Set.indicator];rfl

theorem obs_mono (x:Rows n p):Monotone (fun t=>obs t x):=by
  intro s t h
  change obs s x ≤ obs t x
  rw [obs_eq,obs_eq]
  split_ifs <;> linarith

theorem obs_mem (t:ℝ) (x:Rows n p):obs t x∈Icc (0:ℝ) 1:=by
  rw [obs_eq];split <;> simp

omit [NeZero p] in
theorem obs_int (P:RowLaw p) (t:ℝ):Integrable (obs (n:=n) t) (sample P n) ∧
    (∫x,obs t x ∂sample P n)=rectangleMass P n (cube t):=
  flag_int P n (RowCoefficient.rectangleMeas (cube_test p t).rect)

theorem ans_int (P:RowLaw p) (ν:ProbabilityMeasure ℝ) (ap:0<a)(au:a<1):
    Integrable (ans (n:=n) ν a) (sample P n) ∧
    (∫x,ans ν a x ∂sample P n)=signedError ν n P a+a:=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  refine ⟨(integrable_const _).indicator (accept_measurable ν ap au),?_⟩
  rw [signedError,sub_add_cancel,show ans (n:=n) (p:=p) ν a=
      {x:Rows n p|wildSingle ν .absolute x a}.indicator (fun _=>1) from rfl,
    integral_indicator_const _ (accept_measurable ν ap au),smul_eq_mul,mul_one]
  rfl

/-- A finite signed linear combination of observed cube indicators.
Each radius here is deterministic. -/
structure Probe where
  count:ℕ
  coef:Fin count→ℝ
  point:Fin count→ℝ

def Probe.mass (w:Probe):=∑j,|w.coef j|
def Probe.value (w:Probe) (x:Rows n p):=∑j,w.coef j*obs (w.point j) x
def Probe.drift (w:Probe) (P:RowLaw p) (ν:ProbabilityMeasure ℝ)(n:ℕ)(t:ℝ):=
  ∑j,w.coef j * centerDrift P ν n (cube (w.point j)) t

theorem Probe.pos (w:Probe):0≤w.mass:=Finset.sum_nonneg fun _ _=>abs_nonneg _
theorem Probe.bound (w:Probe)(x:Rows n p):|w.value x|≤w.mass:=by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (obs_mem _ _).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (obs_mem _ _).2

omit [NeZero p] in
theorem Probe.integrable (w:Probe) (P:RowLaw p):Integrable (w.value (n:=n)) (sample P n):=
  integrable_finset_sum _ fun j _=>(obs_int P (w.point j)).1.const_mul _

def adjusted (w:Probe) (ν:ProbabilityMeasure ℝ) (a t:ℝ) (x:Rows n p):=
  ans ν a x-obs t x+w.value x*(wildCDF ν t x-a)

theorem adj_bound (w:Probe) (ν:ProbabilityMeasure ℝ) (av:a∈Icc (0:ℝ) 1) (t:ℝ) (x:Rows n p):
    |adjusted w ν a t x|≤1+w.mass:=by
  rw [adjusted,ans_eq]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact add_le_add (ScaleMix.unit_dist (obs_mem ..) (obs_mem ..))
    ((mul_le_of_le_one_right (abs_nonneg _) (ScaleMix.unit_dist (wildCDF_mem ..) av)).trans (w.bound x))

section
omit [NeZero p]
theorem int_prod {X:Type*} [MeasurableSpace X] {μ:Measure X} {f g:X→ℝ}
    (fi:Integrable f μ) (mg:Measurable g) {b:ℝ} (bd:∀x,|g x|≤b):
    Integrable (fun x=>f x*g x) μ:=by
  apply (fi.norm.mul_const b).mono' (fi.aestronglyMeasurable.mul mg.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (g x)]
  exact mul_le_mul_of_nonneg_left (bd x) (norm_nonneg _)
end

theorem local_int (P:RowLaw p) (ν:ProbabilityMeasure ℝ) (t r:ℝ) (av:a∈Icc (0:ℝ) 1):
    Integrable (fun x=>obs r x*(wildCDF ν t x-a)) (sample P n):=by
  exact int_prod (obs_int P r).1 ((wildCDF_measurable ν t).sub_const a)
    (fun x=>ScaleMix.unit_dist (wildCDF_mem ν t x) av)

theorem adjusted_mean (P:RowLaw p) (ν:ProbabilityMeasure ℝ) (w:Probe) (ap:0<a)(au:a<1) (t:ℝ):
    Integrable (adjusted (p:=p) (n:=n) w ν a t) (sample P n) ∧
    (∫x,adjusted w ν a t x ∂sample P n)=
      (signedError ν n P a+a-rectangleMass P n (cube t))+
      ∑j,w.coef j*localError P (cube (w.point j)) a (wildCDF (n:=n) ν t):=by
  let μ:=sample P n
  let f:=fun j:Fin w.count=>fun x:Rows n p=>w.coef j*(obs (w.point j) x*(wildCDF ν t x-a))
  have fi(j)(_h:j∈Finset.univ):Integrable (f j) μ:=
    (local_int P ν t _ ⟨ap.le,au.le⟩).const_mul _
  have e(x:Rows n p):adjusted w ν a t x=ans ν a x-obs t x+∑j,f j x:=by
    simp only [adjusted,Probe.value,f,Finset.sum_mul,mul_assoc]
  obtain ⟨u,v⟩:=ans_int (n:=n) P ν ap au
  obtain ⟨s,b⟩:=obs_int (n:=n) P t
  constructor
  · simp_rw [show adjusted w ν a t=(fun x:Rows n p=>ans ν a x-obs t x+∑j,f j x) from funext e]
    exact (u.sub s).add (integrable_finset_sum _ fi)
  simp_rw [e]
  have si:Integrable (fun x=>ans ν a x-obs t x) μ:=u.sub s
  rw [integral_add si (integrable_finset_sum _ fi),integral_sub u s,v,b,integral_finset_sum _ fi]
  congr 1;apply Finset.sum_congr rfl;intro j _
  unfold f;rw [integral_const_mul];rfl

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 3. Local inequalities inside a single grid cell -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
variable [NeZero p]

def residO (w:Probe) (n:ℕ) (A:Factor p) (η a:ℝ) (i:ℕ) (x:Rows n p) :=
  obs (radius n A η a i) x - obs (zeroAt A a) x - offset n η i*w.value x
def residF (ν:ProbabilityMeasure ℝ) (n:ℕ) (A:Factor p) (η a:ℝ) (i:ℕ) (x:Rows n p) :=
  wildCDF ν (radius n A η a i) x - wildCDF ν (zeroAt A a) x - offset n η i

def side (ν:ProbabilityMeasure ℝ) (n:ℕ) (A:Factor p) (η a:ℝ)
    (b:ℕ)(f:ℕ→Rows n p→ℝ)(x:Rows n p) :=
  ∑i∈Finset.range n,f (i+b) x*mark ν A η a i x

def obsPart (w:Probe)(ν:ProbabilityMeasure ℝ)(n:ℕ)(A:Factor p)(η a:ℝ)(b:ℕ):=
  side ν n A η a b (residO w n A η a)
def fitPart (ν:ProbabilityMeasure ℝ)(n:ℕ)(A:Factor p)(η a:ℝ)(b:ℕ):=
  side ν n A η a b (fun i x=>|residF ν n A η a i x|)
def budget (w:Probe)(ν:ProbabilityMeasure ℝ)(n:ℕ)(A:Factor p)(η a:ℝ)(x:Rows n p):=
  w.mass*(step n η+fitPart ν n A η a 0 x+fitPart ν n A η a 1 x)+
    (1+w.mass)*missing ν A η a x

theorem side_int [NeZero n] (P:RowLaw p) (ν:ProbabilityMeasure ℝ) {A:Factor p}
    (ok:Correct n A η a) (ep:0<η)(j:ℕ) {f:ℕ→Rows n p→ℝ}
    (fi:∀i, Integrable (f i) (sample P n)):
    Integrable (side ν n A η a j f) (sample P n):=by
  refine integrable_finset_sum _ (fun i hi=>int_prod (fi _) (mark_m ν A η a i) (b:=1) ?_)
  intro x
  rcases mark_cases ok ep (Finset.mem_range.mp hi) ν x with z|z
  · simp [z]
  · simp [z.1]

theorem obsPart_int [NeZero n] (P:RowLaw p)(w:Probe)(ν:ProbabilityMeasure ℝ){A:Factor p}
    (ok:Correct n A η a)(ep:0<η)(j:ℕ):
    Integrable (obsPart w ν n A η a j) (sample P n):=by
  apply side_int P ν ok ep
  intro i
  exact ((obs_int P _).1.sub (obs_int P _).1).sub ((w.integrable P).const_mul _)

theorem fitPart_int [NeZero n] (P:RowLaw p)(ν:ProbabilityMeasure ℝ){A:Factor p}
    (ok:Correct n A η a)(ep:0<η)(j:ℕ):
    Integrable (fitPart ν n A η a j) (sample P n):=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  have m(t:ℝ):Integrable (wildCDF (n:=n) (p:=p) ν t) (sample P n):=
    Concentration.good_int _ (wildCDF_measurable ν t) (wildCDF_mem ν t)
  apply side_int P ν ok ep
  intro i;exact (((m _).sub (m _)).sub (integrable_const _)).abs

theorem missing_int (P:RowLaw p) (ν:ProbabilityMeasure ℝ)(A:Factor p)(n:ℕ)(η a:ℝ):
    Integrable (missing ν A η a) (sample P n):=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  have m(i:ℕ):Integrable (mark ν A η a i) (sample P n):=by
    apply (integrable_const (2:ℝ)).mono' (mark_m ..).aestronglyMeasurable
    filter_upwards with x
    unfold mark leftOf
    rw [Real.norm_eq_abs];split_ifs <;>norm_num
  exact (integrable_const _).sub (integrable_finset_sum _ (fun i _=>m i))

theorem cell [NeZero n] (ν:ProbabilityMeasure ℝ)(w:Probe){A:Factor p}
    (ok:Correct n A η a)(ep:0<η)(x:Rows n p){i:ℕ}(hi:i<n):
    let z:=mark ν A η a i x
    let D:=adjusted w ν a (zeroAt A a) x
    let r:=fun b=>residO w n A η a (i+b) x
    let e:=w.mass*(step n η+|residF ν n A η a i x|+|residF ν n A η a (i+1) x|)
    (r 0-e)*z≤D*z ∧ D*z≤(r 1+e)*z:=by
  intro z D r e
  rcases mark_cases ok ep hi ν x with q|⟨q,lo,up⟩
  · simp [z,q]
  obtain ⟨l,u⟩:=cutoff_bracket ν x lo up
  let v:=wildCDF ν (zeroAt A a) x-a
  let c:=step n η+|residF ν n A η a i x|+|residF ν n A η a (i+1) x|
  have hu (j:ℕ)(hj:j=i ∨ j=i+1): |v+offset n η j|≤c:=by
    have hh:=jump ep n
    have e0:=abs_le.mp (le_refl |residF ν n A η a i x|)
    have e1:=abs_le.mp (le_refl |residF ν n A η a (i+1) x|)
    unfold residF at e0 e1
    rw [next] at e1
    unfold v c residF
    rcases hj with hj|hj <;> subst j <;> rw [next] <;> apply abs_le.mpr <;> constructor <;>
      linarith [e0.1,e0.2,e1.1,e1.2,abs_nonneg (wildCDF ν (radius n A η a i) x-wildCDF ν (zeroAt A a) x-offset n η i),
        abs_nonneg (wildCDF ν (radius n A η a (i+1)) x-wildCDF ν (zeroAt A a) x-(offset n η i+step n η))]
  have aux (j:ℕ)(hj:j=i ∨ j=i+1): |w.value x*(v+offset n η j)|≤e:=by
    rw [abs_mul]
    exact mul_le_mul (w.bound x) (hu j hj) (abs_nonneg _) w.pos
  have L:=(abs_le.mp (aux i (Or.inl rfl))).1
  have U:=(abs_le.mp (aux (i+1) (Or.inr rfl))).2
  simp only [z,q,mul_one,D,r,Nat.add_zero,residO,adjusted,ans_eq]
  unfold v at L U
  constructor
  · linarith only [L,obs_mono x l]
  · linarith only [U,obs_mono x u]

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 4. Summing the two endpoint inequalities on the same data -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
variable [NeZero p][NeZero n]

theorem pathwise (ν:ProbabilityMeasure ℝ)(w:Probe){A:Factor p}
    (ok:Correct n A η a)(ep:0<η)(av:a∈Icc (0:ℝ) 1)(x:Rows n p):
    obsPart w ν n A η a 0 x-budget w ν n A η a x ≤ adjusted w ν a (zeroAt A a) x ∧
    adjusted w ν a (zeroAt A a) x ≤ obsPart w ν n A η a 1 x+budget w ν n A η a x:=by
  let z:=fun i=>mark ν A η a i x
  let D:=adjusted w ν a (zeroAt A a) x
  let r:=fun (i b:ℕ)=>residO w n A η a (i+b) x
  let f:=fun i=>|residF ν n A η a i x|
  let e:=fun i=>w.mass*(step n η+f i+f (i+1))
  have core (i:ℕ) (hi:i∈Finset.range n):
      (r i 0-e i)*z i≤D*z i ∧ D*z i≤(r i 1+e i)*z i:=
    cell ν w ok ep x (Finset.mem_range.mp hi)
  have lo:=Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>(core i hi).1)
  have hi:=Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>(core i hi).2)
  simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib] at lo hi
  rw [←Finset.mul_sum] at lo hi
  have ex: (∑i∈Finset.range n,e i*z i)=w.mass*(step n η*(∑i∈Finset.range n,z i)+
      fitPart ν n A η a 0 x+fitPart ν n A η a 1 x):=by
    simp only [e,mul_assoc,←Finset.mul_sum,add_mul,Finset.sum_add_distrib]
    rfl
  have eU:(∑i∈Finset.range n,e i*z i)≤w.mass*
      (step n η+fitPart ν n A η a 0 x+fitPart ν n A η a 1 x):=by
    rw [ex]
    have z1:(∑i∈Finset.range n,z i)≤1:=sub_nonneg.mp (missing_control ok ep ν x).1
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_of_le_one_right (jump ep n).le z1) le_rfl) le_rfl) w.pos
  have v:=abs_le.mp (adj_bound w ν av (zeroAt A a) x)
  have mp:0≤1-∑i∈Finset.range n,z i:=(missing_control ok ep ν x).1
  have lo' :=mul_le_mul_of_nonneg_right v.1 mp
  have hi' :=mul_le_mul_of_nonneg_right v.2 mp
  change -(1+w.mass)*(1-∑i∈Finset.range n,z i)≤D*_ at lo'
  change D*_≤_ at hi'
  change (∑i∈Finset.range n,r i 0*z i)-budget w ν n A η a x≤D ∧
      D≤(∑i∈Finset.range n,r i 1*z i)+budget w ν n A η a x
  have eq:budget w ν n A η a x=w.mass*(step n η+fitPart ν n A η a 0 x+fitPart ν n A η a 1 x)+
      (1+w.mass)*(1-∑i∈Finset.range n,z i):=rfl
  rw [eq]
  constructor
  · linarith only [lo,lo',eU]
  · linarith only [hi,hi',eU]

def fitCost (P:RowLaw p)(ν:ProbabilityMeasure ℝ)(n:ℕ)(A:Factor p)(η a:ℝ):=
  (∫x,fitPart ν n A η a 0 x ∂sample P n)+(∫x,fitPart ν n A η a 1 x ∂sample P n)
def obsCost (P:RowLaw p)(ν:ProbabilityMeasure ℝ)(n:ℕ)(A:Factor p)(η a:ℝ)(w:Probe):=
  max |∫x,obsPart w ν n A η a 0 x ∂sample P n| |∫x,obsPart w ν n A η a 1 x ∂sample P n|

theorem integrate (P:RowLaw p)(ν:ProbabilityMeasure ℝ)(w:Probe){A:Factor p}
    (ok:Correct n A η a)(ep:0<η)(ap:0<a)(au:a<1):
    |∫x,adjusted w ν a (zeroAt A a) x ∂sample P n|≤
      obsCost P ν n A η a w+w.mass*(step n η+fitCost P ν n A η a)+
      (1+w.mass)*(∫x,missing ν A η a x ∂sample P n):=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have i0:=fitPart_int P ν ok ep 0
  have i1:=fitPart_int P ν ok ep 1
  have j0:=obsPart_int P w ν ok ep 0
  have j1:=obsPart_int P w ν ok ep 1
  have ji:=(adjusted_mean (n:=n) P ν w ap au (zeroAt A a)).1
  have mi:=missing_int P ν A n η a
  have zi:Integrable (fun x=>step n η+fitPart ν n A η a 0 x) μ:=(integrable_const _).add i0
  have fi:Integrable (fun x=>step n η+fitPart ν n A η a 0 x+fitPart ν n A η a 1 x) μ:=zi.add i1
  have bi:Integrable (budget w ν n A η a) μ:=(fi.const_mul _).add (mi.const_mul _)
  have e: (∫x,budget w ν n A η a x ∂μ)=
      w.mass*(step n η+fitCost P ν n A η a)+(1+w.mass)*(∫x,missing ν A η a x ∂μ):=by
    unfold budget fitCost
    rw [integral_add (fi.const_mul _) (mi.const_mul _),integral_const_mul,integral_const_mul,
      integral_add zi i1,integral_add (integrable_const _) i0,integral_const,measureReal_univ_eq_one,one_smul,add_assoc]
  have b:=pathwise ν w ok ep ⟨ap.le,au.le⟩
  have l:=integral_mono (j0.sub bi) ji (fun x=>(b x).1)
  have u:=integral_mono ji (j1.add bi) (fun x=>(b x).2)
  simp only [Pi.sub_apply,Pi.add_apply] at l u
  rw [integral_sub j0 bi,e] at l
  rw [integral_add j1 bi,e] at u
  have p0:|∫x,obsPart w ν n A η a 0 x ∂μ|≤obsCost P ν n A η a w:=le_max_left ..
  have p1:|∫x,obsPart w ν n A η a 1 x ∂μ|≤obsCost P ν n A η a w:=le_max_right ..
  unfold μ at *
  exact abs_le.mpr ⟨by linarith only [l,(abs_le.mp p0).1],by linarith only [u,(abs_le.mp p1).2]⟩

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 5. Uniform comparison for arbitrary deterministic probes -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
variable [NeZero p][NeZero n]

theorem missing_mean (P:RowLaw p)(ν:ProbabilityMeasure ℝ){A:Factor p}
    (ok:Correct n A η a)(ep:0<η)(ha:a∈Icc η (1-η))
    {r:ℝ} (mse:∀ t,curve A t∈Icc (η/2) (1-η/2)→
        (∫x,errSq ν t (curve A t) x ∂sample P n)≤r):
    (∫x,missing ν A η a x ∂sample P n)≤(2/(η/2)^2)*r:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have il:=errSq_integrable μ ν (radius n A η a 0) (a-η/2)
  have ir:=errSq_integrable μ ν (radius n A η a n) (a+η/2)
  have mi:=(missing_int P ν A n η a).const_mul ((η/2)^2)
  have u:=integral_mono mi (il.add ir) (fun x=>(missing_control ok ep ν x).2)
  simp only [Pi.add_apply] at u
  rw [integral_const_mul,integral_add il ir] at u
  have l:curve A (radius n A η a 0)=a-η/2:=by rw [ok.2 0 (by omega),first,sub_eq_add_neg]
  have v:curve A (radius n A η a n)=a+η/2:=by rw [ok.2 n le_rfl,last]
  have b:=mse _ (by rw [l];exact ⟨by linarith [ha.1],by linarith [ha.2]⟩ :
    curve A (radius n A η a 0)∈Icc (η/2) (1-η/2))
  have c:=mse _ (by rw [v];exact ⟨by linarith [ha.1],by linarith [ha.2]⟩ :
    curve A (radius n A η a n)∈Icc (η/2) (1-η/2))
  rw [l] at b;rw [v] at c
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold μ at u;linarith only [u,b,c]

omit [NeZero n] in
theorem signed_bias (P:RowLaw p) (ν:ProbabilityMeasure ℝ) (A:Factor p)
    (w:Probe) (ap:0<a)(au:a<1) {r u:ℝ}
    (g:|rectangleMass P n (cube (zeroAt A a))-a|≤r)
    (loc:∀s:ℝ,|localError P (cube s) a (wildCDF (n:=n) ν (zeroAt A a))-
      centerDrift P ν n (cube s) (zeroAt A a)|≤u):
    |signedError ν n P a+w.drift P ν n (zeroAt A a)-
      ∫x,adjusted w ν a (zeroAt A a) x ∂sample P n|≤r+w.mass*u:=by
  let t:=zeroAt A a
  let f:=fun j=>localError P (cube (w.point j)) a (wildCDF (n:=n) ν t)
  have y:|(∑j,w.coef j*f j)-w.drift P ν n t|≤w.mass*u:=by
    unfold Probe.mass Probe.drift
    rw [←Finset.sum_sub_distrib,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro j _
    rw [←mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (loc _) (abs_nonneg _)
  rw [(adjusted_mean P ν w ap au _).2]
  unfold f t at y
  apply abs_le.mpr
  constructor <;>linarith only [(abs_le.mp y).1,(abs_le.mp y).2,(abs_le.mp g).1,(abs_le.mp g).2]

omit [NeZero n] in
theorem adj_compare (P:RowLaw p) (ν:ProbabilityMeasure ℝ)(A:Factor p)
    (w:Probe) (ap:0<a)(au:a<1) {r u:ℝ}
    (g:|rectangleMass P n (cube (zeroAt A a))-a|≤r)
    (loc:∀s:ℝ,|localError P (cube s) a (wildCDF (n:=n) ν (zeroAt A a))-
      centerDrift P ν n (cube s) (zeroAt A a)|≤u):
    |signedError ν n P a+w.drift P ν n (zeroAt A a)| ≤
      |∫x,adjusted w ν a (zeroAt A a) x ∂sample P n|+r+w.mass*u:=by
  have z:=signed_bias P ν A w ap au g loc
  have t:=abs_le.mp z
  have e:=abs_le.mp (le_refl |∫x,adjusted w ν a (zeroAt A a) x ∂sample P n|)
  exact abs_le.mpr ⟨by linarith only [t.1,e.1],by linarith only [t.2,e.2]⟩

/-- An unconditional comparison with deterministic threshold terms.
The probe can change with the sample size, dimension, population and level. -/
theorem fixed_radii (h:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (A:Factor p),
      Data S M κ K b ρ n P → (∀i j,(∑l,A i l*A j l)=correl P i j) →
      ∀a∈Icc η (1-η),∀ w:Probe, |signedError ν n P a+w.drift P ν n (zeroAt A a)| ≤
      obsCost P ν n A η a w + w.mass*fitCost P ν n A η a + (1+w.mass)*C*relaxed n p:=by
  obtain ⟨J,T,jp,tp,G⟩:=deterministic_cube h.moment h.lower
    (h.lower.trans_le h.ordered) h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨L,Y,lp,_,loc⟩:=centered_local h
  obtain ⟨C,S,cp,_,mse⟩:=actual_mse h
  have ep:=h.eta_pos
  let f:=2/(η/2)^2
  have fp:0<f:=by unfold f;positivity
  refine ⟨1+f*C+J+L,max T (max Y S),by positivity,tp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P A data fac a ha w
  have ok:=correct (n:=n) P A data.std fac ep ha
  have ap:0<a:=ep.trans_le ha.1
  have au:a<1:=by linarith [ha.2]
  have g:=G n p P A (data.restrict (le_max_left ..)) fac (zeroAt A a)
  change |_-curve A (zeroAt A a)|≤_ at g
  rw [ok.1] at g
  have u (s:ℝ):=loc n p P A (data.restrict ((le_max_left ..).trans (le_max_right ..))) fac
    (cube s) (cube_test p s) (zeroAt A a)
  simp only [ok.1] at u
  have v:=mse n p P A (data.restrict ((le_max_right ..).trans (le_max_right ..))) fac
  have z:=missing_mean P ν ok ep ha v
  have x:=adj_compare P ν A w ap au g u
  have y:=integrate P ν w ok ep ap au
  have rp:=(relaxed_pos n p).le
  have stepC:step n η≤relaxed n p:=
    (div_le_div_of_nonneg_right (by linarith [h.eta_lt]:η≤1) (Nat.cast_nonneg n)).trans
      (relaxed_floor (NeZero.pos n) (NeZero.pos p))
  have q:=mul_le_mul_of_nonneg_left z (add_nonneg zero_le_one w.pos)
  unfold f
  linarith only [x,y,q,mul_le_mul_of_nonneg_left stepC w.pos,rp,
    mul_nonneg (mul_nonneg w.pos jp.le) rp,mul_nonneg lp.le rp]

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 6. Total squared offsets and the effect of the fitted slope -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
variable [NeZero p][NeZero n]
def energy (ν:ProbabilityMeasure ℝ)(A:Factor p)(η a:ℝ)(x:Rows n p):=
  2*(content ν A a x-a)^2+2*(step n η)^2

theorem energy_bound {A:Factor p} (ok:Correct n A η a)(ep:0<η)
    (i:ℕ)(hi:i<n)(ν:ProbabilityMeasure ℝ)(x:Rows n p)
    (z:mark ν A η a i x≠0) {j:ℕ}(hj:j≤1):
    (offset n η (i+j))^2≤energy ν A η a x:=by
  obtain ⟨_,lo,up⟩:=(mark_cases ok ep hi ν x).resolve_left z
  have q:=cutoff_bracket ν x lo up
  have u:=curve_mono A q.1
  have v:=curve_mono A q.2
  rw [ok.2 i hi.le] at u
  rw [ok.2 (i+1) hi,next] at v
  have h:|offset n η (i+j)|≤|curve A (fitted ν a x)-a|+step n η:=by
    have e:=jump ep n
    have aa:=abs_le.mp (le_refl |curve A (fitted ν a x)-a|)
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · rw [Nat.add_zero];apply abs_le.mpr;constructor <;>linarith [aa.1,aa.2]
    · rw [next];apply abs_le.mpr;constructor <;>linarith [aa.1,aa.2]
  have k:=sq_le_sq.mpr (h.trans (le_abs_self _))
  apply k.trans
  unfold energy content
  nlinarith [sq_nonneg (|curve A (fitted ν a x)-a|-step n η),sq_abs (curve A (fitted ν a x)-a)]

omit [NeZero n] in
theorem rank_int (P:RowLaw p) (A:Factor p) (ν:ProbabilityMeasure ℝ) (ap:0<a)(au:a<1):
    Integrable (fun x:Rows n p=>(content ν A a x-a)^2) (sample P n):=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  have vm:Measurable (content (n:=n) ν A a):=(curve_mono A).measurable.comp (fitted_measurable ν ap au)
  apply (integrable_const (1:ℝ)).mono' ((vm.sub_const a).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (ScaleMix.unit_dist (curve_range A _) ⟨ap.le,au.le⟩)

theorem energy_mean_aux (P:RowLaw p) (A:Factor p) (ν:ProbabilityMeasure ℝ)
    (ep:0<η)(eu:η<1/2)(ha:a∈Icc η (1-η)) {D R:ℝ} (le:relaxed n p≤R)
    (cap:(∫x,(content ν A a x-a)^2 ∂sample P n)≤D*R):
    Integrable (energy ν A η a) (sample P n) ∧
    (∫x,energy ν A η a x ∂sample P n)≤(2*D+2)*R:=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  have ap:=ep.trans_le ha.1
  have au:a<1:=by linarith [ha.2]
  have v:=(rank_int (n:=n) P A ν ap au).const_mul 2
  refine ⟨v.add (integrable_const _),?_⟩
  unfold energy
  rw [integral_add v (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul]
  have np:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have s:step n η≤1/(n:ℝ):=div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  have h:step n η≤1:=s.trans (one_div_le_one_div_of_le zero_lt_one np |>.trans (by norm_num))
  have t:step n η≤R:=s.trans ((relaxed_floor (NeZero.pos n) (NeZero.pos p)).trans le)
  nlinarith [jump ep n]

theorem side_budget {A:Factor p}(ok:Correct n A η a)(ep:0<η)
    (ν:ProbabilityMeasure ℝ)(x:Rows n p)
    (f:ℕ→Rows n p→ℝ) (j:ℕ) {y:ℝ} (yp:0≤y)
    (bound:∀i,i<n→mark ν A η a i x≠0→f (i+j) x≤y) :
    side ν n A η a j f x≤y:=by
  have mp:=missing_control ok ep ν x
  have s:(∑i∈Finset.range n,mark ν A η a i x)≤1:=sub_nonneg.mp mp.1
  apply le_trans _ (mul_le_of_le_one_right yp s)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases z:mark ν A η a i x=0
  · simp [z]
  have ii:=Finset.mem_range.mp hi
  have k:=((mark_cases ok ep ii ν x).resolve_left z).1
  rw [k,mul_one,mul_one];exact bound i ii z

def charge (w:Probe)(ν:ProbabilityMeasure ℝ) (A:Factor p) (x:Rows n p):=
  ∑i,|w.coef i| *errSq ν (w.point i) (curve A (w.point i)) x
def averaged (w:Probe)(ν:ProbabilityMeasure ℝ) (x:Rows n p):=
  ∑i,w.coef i*wildCDF ν (w.point i) x
def Regular (w:Probe)(A:Factor p)(η:ℝ):Prop:=
  (∑i,w.coef i*curve A (w.point i))=1 ∧ ∀i,curve A (w.point i)∈Icc (η/2) (1-η/2)

omit [NeZero n] in
theorem charge_mean (P:RowLaw p) (A:Factor p) (ν:ProbabilityMeasure ℝ)
    {w:Probe}(reg:Regular w A η) {u:ℝ}
    (mse:∀t,curve A t∈Icc (η/2) (1-η/2)→(∫x,errSq ν t (curve A t) x ∂sample P n)≤u):
    Integrable (charge w ν A) (sample P n) ∧
    (∫x,charge w ν A x ∂sample P n)≤w.mass*u:=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  have fi (i:Fin w.count)(_h:i∈Finset.univ):Integrable
      (fun x=>|w.coef i| *errSq ν (w.point i) (curve A (w.point i)) x) (sample P n):=
    (errSq_integrable _ _ _ _).const_mul _
  refine ⟨integrable_finset_sum _ fi,?_⟩
  unfold charge Probe.mass
  rw [integral_finset_sum _ fi,Finset.sum_mul]
  apply Finset.sum_le_sum;intro i _
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (mse _ (reg.2 i)) (abs_nonneg _)

omit [NeZero n] in
theorem charge_dev {w:Probe} {A:Factor p} (reg:Regular w A η) (ν:ProbabilityMeasure ℝ)
    (x:Rows n p) (d:ℝ):
    |d*(averaged w ν x-1)|≤w.mass*d^2+charge w ν A x:=by
  unfold averaged
  rw [←reg.1,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  unfold charge Probe.mass errSq
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro i _
  rw [←mul_sub,mul_left_comm,abs_mul,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  generalize wildCDF ν (w.point i) x-curve A (w.point i)=q
  rw [abs_mul];nlinarith [sq_nonneg (|d|-|q|),sq_abs d,sq_abs q]

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 7. Fixed-radius response curves and their integration -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
variable [NeZero p]
/-- Response of a deterministic scalar curve after linear interpolation
in the population probability argument. -/
def Response (w:Probe) (A:Factor p) (a:ℝ) (f:ℝ→ℝ) (d:ℝ):=
  f (factorRadius A (a+d))-f (zeroAt A a)-d*∑j,w.coef j*f (w.point j)

def joint (P:RowLaw p) (ν:ProbabilityMeasure ℝ)(n:ℕ)(A:Factor p)(η a:ℝ)(i:ℕ)(t:ℝ):=
  ∫x,obs t x*mark ν A η a i x ∂sample P n

/-- No random cutoff enters the profiles or the two Taylor inequalities. -/
structure Smooth (P:RowLaw p) (ν:ProbabilityMeasure ℝ) (n:ℕ) (A:Factor p)
    (η a:ℝ) (w:Probe) (H r:ℝ):Prop where
  observed : ∃ e:ℕ→ℝ, (∑i∈Finset.range n,e i)≤r ∧
    ∀i,i<n→∀d:ℝ, |d|≤η/2 →
      |Response w A a (joint P ν n A η a i) d| ≤
        H*d^2*(∫x,mark ν A η a i x ∂sample P n)+e i
  fitted : ∃ e:Rows n p→ℝ, Integrable e (sample P n) ∧ (∫x,e x ∂sample P n)≤r ∧
    (∀x,0≤e x) ∧ ∀x,∀d:ℝ, |d|≤η/2 →
      |Response w A a (fun t=>wildCDF ν t x) d| ≤ H*d^2+e x

variable [NeZero n] {A:Factor p}
theorem offset_small (ep:0<η) {i:ℕ}(hi:i≤n):
    |offset n η i|≤η/2:=by
  have b:=last η n
  unfold offset at *
  exact abs_le.mpr ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (jump ep n).le],
    by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (jump ep n).le]⟩

theorem weighted_int {f:Rows n p→ℝ} (P:RowLaw p)(ν:ProbabilityMeasure ℝ)
    (ok:Correct n A η a)(ep:0<η){i:ℕ}(hi:i<n)(fi:Integrable f (sample P n)):
    Integrable (fun x=>f x*mark ν A η a i x) (sample P n):=by
  apply int_prod fi (mark_m ..) (b:=1)
  intro x
  rcases mark_cases ok ep hi ν x with z|z
  · simp [z]
  · simp [z.1]

theorem mean_mark (P:RowLaw p)(ν:ProbabilityMeasure ℝ)
    (ok:Correct n A η a)(ep:0<η){i:ℕ}(hi:i<n):
    Integrable (mark ν A η a i) (sample P n):=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  simpa only [one_mul] using weighted_int P ν ok ep hi (integrable_const (1:ℝ))

theorem obs_integral (P:RowLaw p)(ν:ProbabilityMeasure ℝ)
    (ok:Correct n A η a)(ep:0<η)(w:Probe)(j:ℕ):
    (∫x,obsPart w ν n A η a j x ∂sample P n)=
    ∑i∈Finset.range n,Response w A a (joint P ν n A η a i) (offset n η (i+j)):=by
  let μ:=sample P n
  have fi(i:ℕ)(hi:i∈Finset.range n):Integrable
      (fun x=>residO w n A η a (i+j) x*mark ν A η a i x) μ:=
    weighted_int P ν ok ep (Finset.mem_range.mp hi)
      (((obs_int P _).1.sub (obs_int P _).1).sub ((w.integrable P).const_mul _))
  unfold obsPart side
  rw [integral_finset_sum _ fi]
  apply Finset.sum_congr rfl
  intro i hi
  have k:=Finset.mem_range.mp hi
  have ii(t:ℝ):Integrable (fun x=>obs t x*mark ν A η a i x) μ:=
    weighted_int P ν ok ep k (obs_int P _).1
  let u:=fun l:Fin w.count=>fun x:Rows n p=>w.coef l*(obs (w.point l) x*mark ν A η a i x)
  have ui (l:Fin w.count)(_h:l∈Finset.univ):Integrable (u l) μ:=(ii _).const_mul _
  have vv:Integrable (fun x=>obs (radius n A η a (i+j)) x*mark ν A η a i x-
      obs (zeroAt A a) x*mark ν A η a i x) μ:=(ii _).sub (ii _)
  have eg(x):residO w n A η a (i+j) x*mark ν A η a i x=
      obs (radius n A η a (i+j)) x*mark ν A η a i x-
      obs (zeroAt A a) x*mark ν A η a i x-(offset n η (i+j))*(∑l,u l x):=by
    simp only [residO,Probe.value,u,sub_mul,mul_assoc,Finset.sum_mul]
  simp_rw [eg]
  rw [integral_sub vv ((integrable_finset_sum _ ui).const_mul _),integral_sub (ii _) (ii _),
    integral_const_mul,integral_finset_sum _ ui]
  unfold Response
  congr 2
  apply Finset.sum_congr rfl;intro l _
  unfold u;rw [integral_const_mul];rfl

theorem side_energy (P:RowLaw p)(ν:ProbabilityMeasure ℝ)
    (ok:Correct n A η a)(ep:0<η){j:ℕ}(hj:j≤1)
    (ei:Integrable (energy ν A η a) (sample P n)):
    (∑i∈Finset.range n,(offset n η (i+j))^2*(∫x,mark ν A η a i x ∂sample P n))
    ≤∫x,energy ν A η a x ∂sample P n:=by
  let f:=fun i:ℕ=>fun _:Rows n p=>(offset n η i)^2
  have fi(i:ℕ)(hi:i∈Finset.range n):Integrable
      (fun x=>f (i+j) x*mark ν A η a i x) (sample P n):=
    (mean_mark P ν ok ep (Finset.mem_range.mp hi)).const_mul _
  have b(x:Rows n p):side ν n A η a j f x≤energy ν A η a x:=
    side_budget ok ep ν x f j (by unfold energy;positivity)
      (fun i hi z=>energy_bound ok ep i hi ν x z hj)
  apply le_trans _ (integral_mono (integrable_finset_sum _ fi) ei b)
  rw [integral_finset_sum _ fi]
  exact le_of_eq (Finset.sum_congr rfl fun i _=>by unfold f;rw [integral_const_mul])

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 8. From linear response estimates to two error bounds -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
variable [NeZero p][NeZero n] {A:Factor p} {H r E V:ℝ} {P:RowLaw p} {w:Probe}
theorem Smooth.obs_bound (sm:Smooth P ν n A η a w H r)
    (ok:Correct n A η a)(ep:0<η)(hn:0≤H)
    (ei:Integrable (energy ν A η a) (sample P n))
    (eu:(∫x,energy ν A η a x ∂sample P n)≤E):
    obsCost P ν n A η a w≤H*E+r:=by
  obtain ⟨e,cap,est⟩:=sm.observed
  have b (j:ℕ)(hj:j≤1):
      |∫x,obsPart w ν n A η a j x ∂sample P n|≤H*E+r:=by
    rw [obs_integral P ν ok ep w j]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>
      est i (Finset.mem_range.mp hi) (offset n η (i+j))
        (offset_small ep (by have :=Finset.mem_range.mp hi;omega)))).trans
    rw [Finset.sum_add_distrib]
    apply add_le_add _ cap
    simp only [mul_assoc,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((side_energy P ν ok ep hj ei).trans eu) hn
  exact max_le (b 0 (by decide)) (b 1 le_rfl)

theorem Smooth.fit_bound (sm:Smooth P ν n A η a w H r)
    (ok:Correct n A η a)(ep:0<η)(hn:0≤H)(reg:Regular w A η)
    (ei:Integrable (energy ν A η a) (sample P n))
    (eu:(∫x,energy ν A η a x ∂sample P n)≤E)
    (mse:∀t,curve A t∈Icc (η/2) (1-η/2)→(∫x,errSq ν t (curve A t) x ∂sample P n)≤V):
    fitCost P ν n A η a≤2*((H+w.mass)*E+r+w.mass*V):=by
  obtain ⟨e,ei',cap,en,est⟩:=sm.fitted
  obtain ⟨ci,cu⟩:=charge_mean P A ν reg mse
  have hp:=add_nonneg hn w.pos
  let g:=fun x:Rows n p=>(H+w.mass)*energy ν A η a x+e x+charge w ν A x
  have gi:Integrable g (sample P n):=((ei.const_mul _).add ei').add ci
  have gu:(∫x,g x ∂sample P n)≤(H+w.mass)*E+r+w.mass*V:=by
    have yi:Integrable (fun x=>(H+w.mass)*energy ν A η a x+e x) (sample P n):=
      (ei.const_mul _).add ei'
    unfold g
    rw [integral_add yi ci,integral_add (ei.const_mul _) ei',integral_const_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left eu hp) cap) cu
  have b(j:ℕ)(hj:j≤1):
      (∫x,fitPart ν n A η a j x ∂sample P n)≤ (H+w.mass)*E+r+w.mass*V:=by
    apply le_trans _ gu
    apply integral_mono (fitPart_int P ν ok ep j) gi
    intro x
    have gp:0≤g x:=by
      have cp:0≤charge w ν A x:=by unfold charge errSq;positivity
      exact add_nonneg (add_nonneg (mul_nonneg hp (by unfold energy;positivity)) (en x)) cp
    apply side_budget ok ep ν x _ j gp
    intro i hi z
    let d:=offset n η (i+j)
    have ds:|d|≤η/2:=offset_small ep (by omega)
    have y:=est x d ds
    have c:=charge_dev reg ν x d
    have q:d^2≤energy ν A η a x:=energy_bound ok ep i hi ν x z hj
    have eq:residF ν n A η a (i+j) x =
        Response w A a (fun t=>wildCDF ν t x) d + d*(averaged w ν x-1):=by
      change wildCDF ν (factorRadius A (a+d)) x-wildCDF ν (zeroAt A a) x-d=_
      unfold Response averaged;ring
    rw [eq]
    apply (abs_add_le ..).trans
    unfold g
    linarith only [y,c,mul_le_mul_of_nonneg_left q hp]
  unfold fitCost
  rw [two_mul]
  exact add_le_add (b 0 (by decide)) (b 1 le_rfl)

theorem blend {s d u v c r R e h k:ℝ}
    (x:|s+d|≤u+k*v+(1+k)*c*R)
    (y:u≤h*e+r) (z:v≤2*((h+k)*e+r+k*c*R)) (b:|d|≤k*r)
    (kn:0≤k):|s|≤(h+2*k*(h+k))*e+(1+3*k)*r+(1+k+2*k^2)*c*R:=by
  have a:=abs_sub ((s+d)) d
  rw [add_sub_cancel_right] at a
  linarith only [a,b,x,y,mul_le_mul_of_nonneg_left z kn]

def driftControl (P:RowLaw p)(ν:ProbabilityMeasure ℝ)(n:ℕ)(A:Factor p)(a:ℝ)(w:Probe)(r:ℝ):Prop:=
  ∀i,|centerDrift P ν n (cube (w.point i)) (zeroAt A a)|≤r
omit [NeZero n] in
theorem drift_bound (dc:driftControl P ν n A a w r):
    |w.drift P ν n (zeroAt A a)|≤w.mass*r:=by
  unfold Probe.drift Probe.mass
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _;rw [abs_mul];exact mul_le_mul_of_nonneg_left (dc _) (abs_nonneg _)

def poly (L:ℝ):=1+L+2*L^2
theorem poly_pos {L:ℝ}(lp:0≤L):0≤poly L:=by unfold poly;positivity

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 9. Transfer allowing growing response constants -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand

def total (C L H T:ℝ):=
   (H+2*L*(H+L))*C+(1+3*L)*T+poly L*C

theorem total_mono {C c L l H h T t:ℝ} (cp:0≤c)(lp:0≤l)(hp:0≤h)(tp:0≤t)
   (cle:c≤C)(lle:l≤L)(hle:h≤H)(tle:t≤T): total c l h t≤total C L H T:=by
  unfold total poly
  have :=lp.trans lle
  have :=hp.trans hle
  gcongr

theorem smooth_rate (h:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (A:Factor p),
      Data S M κ K b ρ n P → (∀i j,(∑l,A i l*A j l)=correl P i j) →
      ∀a∈Icc η (1-η),∀ (w:Probe) (H T:ℝ), 0≤H→0≤T→Regular w A η →
      Smooth P ν n A η a w H (T*gridRate n p) →
      driftControl P ν n A a w (T*gridRate n p) →
      |signedError ν n P a| ≤ total C w.mass H T * gridRate n p:=by
  obtain ⟨D,S,dp,sp,bound⟩:=fixed_radii h
  obtain ⟨J,Y,jp,_,content⟩:=rank_square h
  obtain ⟨L,Z,lp,_,mse⟩:=actual_mse h
  let C:=D+(2*J+2)+L
  have cp:0<C:=by unfold C;positivity
  refine ⟨C,max S (max Y Z),cp,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P A data fac a ha w H T h0 _ reg sm dc
  have ep:=h.eta_pos
  have ok:=correct (n:=n) P A data.std fac ep ha
  have gr:0≤gridRate n p:=(relaxed_pos n p).le.trans (grid_lower n p)
  have y:=content n p P A (data.restrict ((le_max_left ..).trans (le_max_right ..))) fac a ha
  have z:=mse n p P A (data.restrict ((le_max_right ..).trans (le_max_right ..))) fac
  obtain ⟨ei,eu⟩:=energy_mean_aux P A ν ep h.eta_lt ha (grid_lower n p) y
  have cm:(∫x,energy ν A η a x ∂sample P n)≤C*gridRate n p:=
    eu.trans (mul_le_mul_of_nonneg_right (by unfold C;linarith) gr)
  have a1:=sm.obs_bound ok ep h0 ei cm
  have a2:=sm.fit_bound ok ep h0 reg ei cm (V:=C*gridRate n p)
    (fun t ht=>(z t ht).trans (mul_le_mul (by unfold C;linarith) (grid_lower n p)
      (relaxed_pos n p).le cp.le))
  have b:=bound n p P A (data.restrict (le_max_left ..)) fac a ha w
  have g:=(add_nonneg zero_le_one w.pos)
  have x:=b.trans (add_le_add le_rfl
    (show (1+w.mass)*D*relaxed n p ≤ (1+w.mass)*C*gridRate n p from
    mul_le_mul (mul_le_mul_of_nonneg_left (by unfold C;linarith) g)
      (grid_lower n p) (relaxed_pos n p).le (mul_nonneg g cp.le)))
  rw [←mul_assoc w.mass C] at a2
  apply (blend x a1 a2 (drift_bound dc) w.pos).trans_eq
  unfold total poly;ring

/-- This condition uses marginal and joint subprobabilities at deterministic
thresholds, with no acceptance probabilities or random quantiles. -/
def Windows (ν:ProbabilityMeasure ℝ)(η β M κ K b ρ:ℝ)(growth:ℕ→ℝ):Prop:=
  ∃ (S W:ℝ),0<S ∧ 0<W ∧ ∀ (n p:ℕ)[NeZero n][NeZero p], (p:ℝ)≤exp ((n:ℝ)^β) →
    ∀ (P:RowLaw p)(A:Factor p), Data S M κ K b ρ n P →
    (∀i j,(∑l,A i l*A j l)=correl P i j) →
    ∀a∈Icc η (1-η), ∃w:Probe, let G:=W*growth n
      w.mass≤G ∧ Regular w A η ∧ Smooth P ν n A η a w G (G*gridRate n p) ∧
      driftControl P ν n A a w (G*gridRate n p)

def extended (growth:ℕ→ℝ)(n p:ℕ):=(growth n)^2*gridRate n p
theorem total_scale {C W z:ℝ}(cp:0<C)(wp:0<W)(zp:1≤z):
    total C (W*z) (W*z) (W*z)≤total C W W W*z^2:=by
  unfold total poly
  have x:0≤z^2-z:=by nlinarith
  have y:0≤z^2-1:=by nlinarith
  linarith only [mul_nonneg cp.le y,mul_nonneg (mul_pos cp wp).le x,mul_nonneg wp.le x]

theorem uniform_of_windows (h:Parameters ν B η β M κ K b ρ)
    {growth:ℕ→ℝ}(gp:∀n:ℕ,1≤growth n)
    (local_law:Windows ν η β M κ K b ρ growth):
    Upper (extended growth) ν η β M κ K b ρ:=by
  obtain ⟨S,W,sp,wp,Y⟩:=local_law
  obtain ⟨C,U,cp,_,F⟩:=smooth_rate h
  refine ⟨total C W W W,max S U,by unfold total poly;positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp dim P data
  obtain ⟨A,fac⟩:=Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
  apply (uniform_iff h.eta_pos h.eta_lt _).mpr
  intro a ha
  obtain ⟨w,bnd,reg,sm,dc⟩:=Y n p dim P A (data.restrict (le_max_left ..)) fac a ha
  have zg:=zero_le_one.trans (gp n)
  have gm:=mul_nonneg wp.le zg
  have x:=F n p P A (data.restrict (le_max_right ..)) fac a ha w _ _ gm gm reg sm dc
  have y:=total_mono cp.le w.pos gm gm le_rfl bnd le_rfl le_rfl
  apply x.trans
  rw [extended,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (y.trans (total_scale cp wp (gp n)))
    ((relaxed_pos n p).le.trans (grid_lower n p))

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 10. Local inversion at half of the realized deviation -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
variable [NeZero p] {A:Factor p} {H r E V:ℝ} {P:RowLaw p} {w:Probe}

theorem local_sq {v z e C h g:ℝ} (hn:0<h)(vn:0≤v)(vu:v≤1)
    (_zn:0≤z)(en:0≤e)(cn:0≤C) (small:C*h≤1)(gn:0≤g)
    (out:h<v → h^2≤g) (inside:0<v → v≤h → v/2≤z+C*(v/2)^2+e):
    v^2≤16*z^2+8*e+(1/h^2)*g:=by
  have pos:0≤1/h^2*g:=by positivity
  by_cases o:h<v
  · have l:1≤1/h^2*g:=by rw [one_div,le_inv_mul_iff₀] <;> first | positivity | linarith [out o]
    nlinarith
  have vh:=le_of_not_gt o
  rcases vn.eq_or_lt with f|f
  · rw [←f];nlinarith
  have w:=inside f vh
  have cv:C*v≤1:=(mul_le_mul_of_nonneg_left vh cn).trans small
  have u:v≤4*z+4*e:=by linarith [mul_le_mul_of_nonneg_right cv vn]
  linarith [mul_le_mul_of_nonneg_right u vn,mul_le_mul_of_nonneg_left vu en,sq_nonneg (v-4*z)]

theorem shaped_sq [NeZero n] (ν:ProbabilityMeasure ℝ)(reg:Regular w A η)
    (hp:0≤H) (level:∀d:ℝ, |d|≤η/2→curve A (factorRadius A (a+d))=a+d)
    (av:a∈Icc (0:ℝ) 1) (x:Rows n p) {e h:ℝ} (en:0≤e)(hn:0<h)(hu:h≤η/2)
    (small:(H+w.mass)*h≤1)
    (sm:∀d:ℝ, |d|≤η/2 → |Response w A a (fun t=>wildCDF ν t x) d| ≤ H*d^2+e):
    (content ν A a x-a)^2 ≤
      16*errSq ν (zeroAt A a) a x+8*(e+charge w ν A x)+
      (1/h^2)*bracketCost ν (factorRadius A (a+ -h)) (factorRadius A (a+h)) a h x:=by
  let v:=|content ν A a x-a|
  let T:=fun d=>factorRadius A (a+d)
  let z:=|wildCDF ν (zeroAt A a) x-a|
  let g:=bracketCost ν (T (-h)) (T h) a h x
  have gn:0≤g:=by unfold g bracketCost errSq;positivity
  have ec:0≤e+charge w ν A x:=by unfold charge errSq;positivity
  have vue:v≤1:=ScaleMix.unit_dist (curve_range ..) av
  have br (d:ℝ)(dp:0<d)(du:d≤η/2)(lo:wildCDF ν (T (-d)) x<a)(hi:a≤wildCDF ν (T d) x):v≤d:=by
    obtain ⟨l,u⟩:=cutoff_bracket ν x lo hi
    have y:=curve_mono A l
    have f:=curve_mono A u
    rw [show curve A (T (-d))=a+ -d from level _ (by rwa [abs_neg,abs_of_pos dp])] at y
    rw [show curve A (T d)=a+d from level _ (by rwa [abs_of_pos dp])] at f
    unfold v content;apply abs_le.mpr;constructor <;>linarith
  have out:h<v→h^2≤g:=by
    intro bad
    rcases bracket_or_cost ν x (T (-h)) (T h) a hn with ⟨l,u⟩|j
    · have y:=curve_mono A l
      have f:=curve_mono A u
      rw [show curve A (T (-h))=a+ -h from level _ (by rwa [abs_neg,abs_of_pos hn])] at y
      rw [show curve A (T h)=a+h from level _ (by rwa [abs_of_pos hn])] at f
      exact (not_le.mpr bad (abs_le.mpr ⟨by unfold content;linarith,by unfold content;linarith⟩)).elim
    exact j
  have atD (d:ℝ)(du:|d|≤η/2):
      |wildCDF ν (T d) x-(a+d)|≤z+(H+w.mass)*d^2+(e+charge w ν A x):=by
    have m:=sm d du
    have q:=charge_dev reg ν x d
    change |wildCDF ν (T d) x-wildCDF ν (zeroAt A a) x-d*averaged w ν x|≤_ at m
    have hz:=abs_le.mp (le_refl z)
    unfold z at *
    apply abs_le.mpr
    constructor <;>linarith only [(abs_le.mp q).1,(abs_le.mp q).2,(abs_le.mp m).1,(abs_le.mp m).2,hz.1,hz.2]
  have ins:0<v → v≤h → v/2≤z+(H+w.mass)*(v/2)^2+(e+charge w ν A x):=by
    intro vp vu
    have dp:=half_pos vp
    have du:v/2≤η/2:=by linarith
    have u:=(abs_le.mp (atD (v/2) (by rwa [abs_of_pos dp]))).1
    have l:=(abs_le.mp (atD (-(v/2)) (by rwa [abs_neg,abs_of_pos dp]))).2
    apply le_of_not_gt;intro c
    have bv:=br _ dp du (by linarith) (by linarith)
    linarith
  have i:=local_sq hn (show 0≤v from abs_nonneg _) vue (show 0≤z from abs_nonneg _)
    ec (add_nonneg hp w.pos) small gn out ins
  unfold v z at i
  rw [sq_abs,sq_abs] at i
  exact i

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 11. An improved second moment under the fitted response estimate -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
variable [NeZero p][NeZero n] {A:Factor p} {H r v L:ℝ} {P:RowLaw p} {w:Probe}

def threshold (η L:ℝ):=min (η/2) (1/(2*L))
theorem threshold_specs (ep:0<η)(lp:0<L):
    0<threshold η L ∧ threshold η L≤η/2 ∧ 2*L*threshold η L≤1:=by
  refine ⟨lt_min (half_pos ep) (by positivity),min_le_left ..,?_⟩
  apply (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity:0≤2*L)).trans
  exact le_of_eq (by field_simp)

def scaleC (η L:ℝ):=16+8*L+(1/(threshold η L)^2)*2
theorem sc_pos (η:ℝ)(lp:0<L):0<scaleC η L:=by
  unfold scaleC;positivity

theorem smooth_second (sm:Smooth P ν n A η a w H r)
    (ok:Correct n A η a)(ep:0<η)(ha:a∈Icc η (1-η))(hn:0≤H)(reg:Regular w A η)
    (lp:0<L)(lh:H≤L)(lw:w.mass≤L) (vp:0≤v)
    (level:∀d:ℝ, |d|≤η/2→curve A (factorRadius A (a+d))=a+d)
    (mse:∀t,curve A t∈Icc (η/2) (1-η/2)→(∫x,errSq ν t (curve A t) x ∂sample P n)≤v):
    (∫x,(content ν A a x-a)^2 ∂sample P n)≤scaleC η L*v+8*r:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  obtain ⟨e,ei,cap,en,est⟩:=sm.fitted
  obtain ⟨ci,cu⟩:=charge_mean P A ν reg mse
  have ap:=ep.trans_le ha.1
  have au:=ha.2.trans_lt (by linarith:1-η<1)
  let h:=threshold η L
  obtain ⟨hp,hu,hh⟩:=threshold_specs ep lp
  have e0:=errSq_integrable μ ν (zeroAt A a) a
  have cent:curve A (zeroAt A a)∈Icc (η/2) (1-η/2):=by
    rw [ok.1];exact ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have iz:=mse _ cent
  rw [ok.1] at iz
  have p:PointwiseMSE μ ν (curve A) η (sqrt v):=by
    intro t ht;rw [sq_sqrt vp];exact mse t ht
  have l:curve A (factorRadius A (a+ -h))=a-h:=by
    rw [level _ (by rw [abs_neg,abs_of_pos hp];exact hu),sub_eq_add_neg]
  have u:=level h (by rw [abs_of_pos hp];exact hu)
  obtain ⟨bi,bc⟩:=bracket_cost_mean p ha hp hu l u
  rw [sq_sqrt vp] at bc
  have bound:(H+w.mass)*h≤1:=
    le_trans (mul_le_mul_of_nonneg_right (add_le_add lh lw) hp.le) (by rw [←two_mul];exact hh)
  have z:=integral_mono (rank_int (n:=n) P A ν ap au)
    (((e0.const_mul 16).add ((ei.add ci).const_mul 8)).add (bi.const_mul (1/h^2)))
    (fun x=>shaped_sq ν reg hn level ⟨ap.le,au.le⟩ x (en x) hp hu bound (est x))
  have gi:Integrable (fun x=>16*errSq ν (zeroAt A a) a x+8*(e x+charge w ν A x)) μ:=
    (e0.const_mul _).add ((ei.add ci).const_mul _)
  have ti:Integrable (fun x=>e x+charge w ν A x) μ:=ei.add ci
  simp only [Pi.add_apply] at z
  rw [integral_add gi (bi.const_mul _),integral_add (e0.const_mul _) (ti.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add ei ci] at z
  change _≤(16+8*L+(1/h^2)*2)*v+8*r
  have sc:=mul_le_mul_of_nonneg_left bc (by positivity:0≤1/h^2)
  unfold μ at z sc
  linarith only [z,sc,iz,cap,cu,mul_le_mul_of_nonneg_right lw vp]

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 12. The transfer without the additional logarithm -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

/-- A sufficient deterministic condition with constant response bounds.
The hypotheses only test the centered law and the observed statistic at
deterministic radii. The estimated quantile does not occur in these tests. -/
def UniformWindows (ν:ProbabilityMeasure ℝ)(η β M κ K b ρ:ℝ):Prop:=
  ∃ (S L:ℝ),0<S ∧ 0<L ∧ ∀ (n p:ℕ)[NeZero n][NeZero p], (p:ℝ)≤exp ((n:ℝ)^β) →
    ∀ (P:RowLaw p)(A:Factor p), Data S M κ K b ρ n P →
    (∀i j,(∑l,A i l*A j l)=correl P i j) →
    ∀a∈Icc η (1-η), ∃w:Probe, w.mass≤L ∧ Regular w A η ∧
      Smooth P ν n A η a w L (L*relaxed n p) ∧
      driftControl P ν n A a w (L*relaxed n p)

/-- No log n loss in the transfer at bounded response constants. -/
theorem relaxed_of_windows (h:Parameters ν B η β M κ K b ρ)
    (local_law:UniformWindows ν η β M κ K b ρ):
    Upper relaxed ν η β M κ K b ρ:=by
  obtain ⟨S,L,sp,lp,Y⟩:=local_law
  obtain ⟨D,U,dp,_,bound⟩:=fixed_radii h
  obtain ⟨J,T,jp,_,mse⟩:=actual_mse h
  let Z:=scaleC η L*J+8*L
  have zp:0<Z:=add_pos (mul_pos (sc_pos η lp) jp) (by positivity)
  let C:=D+(2*Z+2)+J
  have cp:0<C:=by unfold C;positivity
  refine ⟨total C L L L,max S (max U T),by unfold total poly;positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp dim P data
  obtain ⟨A,fac⟩:=Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
  apply (uniform_iff h.eta_pos h.eta_lt _).mpr
  intro a ha
  obtain ⟨w,lw,reg,sm,dc⟩:=Y n p dim P A (data.restrict (le_max_left ..)) fac a ha
  have level(d:ℝ)(dh:|d|≤η/2):curve A (factorRadius A (a+d))=a+d:=
    reference_level P A data.std fac (half_pos h.eta_pos)
      ⟨by linarith [ha.1,(abs_le.mp dh).1],by linarith [ha.2,(abs_le.mp dh).2]⟩
  have ok:=correct (n:=n) P A data.std fac h.eta_pos ha
  have rp:=(relaxed_pos n p).le
  have m:=mse n p P A (data.restrict ((le_max_right ..).trans (le_max_right ..))) fac
  have v:=(smooth_second sm ok h.eta_pos ha lp.le reg lp le_rfl lw
    (mul_nonneg jp.le rp) level m).trans_eq (by unfold Z;ring : _=Z*relaxed n p)
  obtain ⟨ei,eu⟩:=energy_mean_aux P A ν h.eta_pos h.eta_lt ha le_rfl v
  have cm:=eu.trans (mul_le_mul_of_nonneg_right (by unfold C;linarith:2*Z+2≤C) rp)
  have z:=sm.obs_bound ok h.eta_pos lp.le ei cm
  have f:=sm.fit_bound ok h.eta_pos lp.le reg ei cm (V:=C*relaxed n p)
    (fun t ht=>(m t ht).trans (mul_le_mul_of_nonneg_right (by unfold C;linarith) rp))
  have b0:=bound n p P A (data.restrict ((le_max_left ..).trans (le_max_right ..))) fac a ha w
  have g:=add_nonneg zero_le_one w.pos
  have x:=b0.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by unfold C;linarith:D≤C) g) rp))
  rw [←mul_assoc w.mass C] at f
  apply (blend x z f (drift_bound dc) w.pos).trans
  have q:=total_mono cp.le w.pos lp.le lp.le le_rfl lw le_rfl le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right q rp)
  unfold total poly
  exact le_of_eq (by ring)

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 13. A deterministic annulus and signed conditional increments -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
variable [NeZero p] {A:Factor p}
def low (A:Factor p)(η a:ℝ):=factorRadius A (a-η/2)
def high (A:Factor p)(η a:ℝ):=factorRadius A (a+η/2)

/-- A positive average over a deterministic annulus. -/
def annulus (A:Factor p)(η a:ℝ):Probe:=
  ⟨2,![(1/η),-(1/η)],![high A η a,low A η a]⟩

omit [NeZero p] in
theorem mass (A:Factor p)(ep:0<η)(a:ℝ):(annulus A η a).mass=2/η:=by
  simp [annulus,Probe.mass,Fin.sum_univ_two,abs_of_pos (inv_pos.mpr ep)];ring

omit [NeZero p] in
theorem value (A:Factor p) (η a:ℝ) (x:Rows n p):
    (annulus A η a).value x=(obs (high A η a) x-obs (low A η a) x)/η:=by
  simp [annulus,Probe.value,Fin.sum_univ_two];ring

def annularDrift (P:RowLaw p)(ν:ProbabilityMeasure ℝ)(n:ℕ)(A:Factor p)(η a:ℝ):=
  (centerDrift P ν n (cube (high A η a)) (zeroAt A a)-
   centerDrift P ν n (cube (low A η a)) (zeroAt A a))/η

theorem drift_eq (P:RowLaw p)(ν:ProbabilityMeasure ℝ)(n:ℕ)(A:Factor p)(η a:ℝ):
    (annulus A η a).drift P ν n (zeroAt A a)=annularDrift P ν n A η a:=by
  simp [annulus,Probe.drift,annularDrift,Fin.sum_univ_two];ring

variable [NeZero n]
theorem annulus_nonneg (ok:Correct n A η a)(ep:0<η)(x:Rows n p):
    0≤(annulus A η a).value x:=by
  rw [value]
  refine div_nonneg (sub_nonneg.mpr (obs_mono x ?_)) ep.le
  have l:=ok.2 0 (Nat.zero_le _)
  have u:=ok.2 n le_rfl
  unfold radius at l u
  rw [first,←sub_eq_add_neg] at l
  rw [last] at u
  unfold low high
  by_contra! b
  have v:=curve_mono A b.le
  linarith

/-- A sum of deterministic-threshold tests. The first index chooses
the endpoint of the observed increment. The other endpoint is used
for the conditional multiplier increment. -/
def test (ν:ProbabilityMeasure ℝ)(n:ℕ)(A:Factor p)(η a:ℝ)(j k:ℕ)(x:Rows n p):=
  ∑i∈Finset.range n,(obs (radius n A η a (i+j)) x-obs (zeroAt A a) x-
    (annulus A η a).value x*(wildCDF ν (radius n A η a (i+k)) x-wildCDF ν (zeroAt A a) x))*
      mark ν A η a i x

def gap (P:RowLaw p)(ν:ProbabilityMeasure ℝ)(n:ℕ)(A:Factor p)(η a:ℝ)(j k:ℕ):=
  ∫x,test ν n A η a j k x ∂sample P n

theorem test_int (P:RowLaw p)(ν:ProbabilityMeasure ℝ)
    (ok:Correct n A η a)(ep:0<η)(j k:ℕ):
    Integrable (test ν n A η a j k) (sample P n):=by
  apply integrable_finset_sum
  intro i hi
  refine weighted_int P ν ok ep (Finset.mem_range.mp hi)
    (((obs_int P _).1.sub (obs_int P _).1).sub ?_)
  exact int_prod ((annulus A η a).integrable P)
    ((wildCDF_measurable ν _).sub (wildCDF_measurable ν _))
    (fun x=>ScaleMix.unit_dist (wildCDF_mem ν _ x) (wildCDF_mem ν _ x))

theorem signed_path (ν:ProbabilityMeasure ℝ) (ok:Correct n A η a)(ep:0<η)
    (av:a∈Icc (0:ℝ) 1) (x:Rows n p):
    let W:=annulus A η a
    let D:=adjusted W ν a (zeroAt A a) x
    let c:=(1+W.mass)*missing ν A η a x
    test ν n A η a 0 1 x - c ≤ D ∧ D ≤ test ν n A η a 1 0 x+c:=by
  intro W D c
  let u:=fun i j k=>obs (radius n A η a (i+j)) x-obs (zeroAt A a) x-
    W.value x*(wildCDF ν (radius n A η a (i+k)) x-wildCDF ν (zeroAt A a) x)
  let z:=fun i=>mark ν A η a i x
  have local_test (i:ℕ)(hi:i∈Finset.range n):
      u i 0 1*z i ≤ D*z i ∧ D*z i ≤ u i 1 0*z i:=by
    rcases mark_cases ok ep (Finset.mem_range.mp hi) ν x with b|⟨b,l,r⟩
    · simp [z,b]
    obtain ⟨q,t⟩:=cutoff_bracket ν x l r
    have pos:0≤W.value x:=annulus_nonneg ok ep x
    simp only [u,D,z,b,mul_one,adjusted,ans_eq,Nat.add_zero]
    constructor
    · linarith only [obs_mono x q,mul_le_mul_of_nonneg_left r pos]
    · linarith only [obs_mono x t,mul_le_mul_of_nonneg_left l.le pos]
  have l:test ν n A η a 0 1 x ≤ ∑i∈Finset.range n,D*z i:=
    Finset.sum_le_sum fun i hi=>(local_test i hi).1
  have r:(∑i∈Finset.range n,D*z i) ≤ test ν n A η a 1 0 x:=
    Finset.sum_le_sum fun i hi=>(local_test i hi).2
  rw [←Finset.mul_sum] at l r
  have m:0≤missing ν A η a x:=(missing_control ok ep ν x).1
  have b:=abs_le.mp (adj_bound W ν av (zeroAt A a) x)
  have v:D*(missing ν A η a x)≤c:=mul_le_mul_of_nonneg_right b.2 m
  have y: -c≤D*(missing ν A η a x):=by
    unfold c;rw [←neg_mul]; exact mul_le_mul_of_nonneg_right b.1 m
  have eq:missing ν A η a x=1-∑i∈Finset.range n,z i:=rfl
  rw [eq] at v y
  constructor <;>linarith only [v,y,l,r]

end SelfNormalized.WildCube.RankFit
end
end

/-! ## 14. Signed bounds for the full class and a sufficient comparison -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.RankFit
open Experiments Specification EmpiricalCube Gaussian Replica Observed
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ a : ℝ}
set_option maxHeartbeats 1250000

open ShortBand
variable [NeZero p][NeZero n] {A:Factor p}
theorem signed_integral (P:RowLaw p) (ν:ProbabilityMeasure ℝ)
    (ok:Correct n A η a)(ep:0<η)(ap:0<a)(au:a<1):
    let D:=∫x,adjusted (annulus A η a) ν a (zeroAt A a) x ∂sample P n
    let r:=(1+2/η)*(∫x,missing ν A η a x ∂sample P n)
    gap P ν n A η a 0 1-r≤D ∧ D≤gap P ν n A η a 1 0+r:=by
  intro D r
  have ad:=(adjusted_mean (n:=n) P ν (annulus A η a) ap au (zeroAt A a)).1
  have l:=test_int P ν ok ep 0 1
  have u:=test_int P ν ok ep 1 0
  have m:=(missing_int P ν A n η a).const_mul (1+(annulus A η a).mass)
  have low:=integral_mono (l.sub m) ad (fun x=>(signed_path ν ok ep ⟨ap.le,au.le⟩ x).1)
  have high:=integral_mono ad (u.add m) (fun x=>(signed_path ν ok ep ⟨ap.le,au.le⟩ x).2)
  simp only [Pi.sub_apply,Pi.add_apply] at low high
  rw [integral_sub l m,integral_const_mul,mass A ep] at low
  rw [integral_add u m,integral_const_mul,mass A ep] at high
  exact ⟨low,high⟩

/-- A two-sided signed comparison with an R-sized remainder for the full
data class. All terms bounding the signed error use deterministic thresholds. -/
theorem annular_sandwich (h:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (A:Factor p),
      Data S M κ K b ρ n P → (∀i j,(∑l,A i l*A j l)=correl P i j) →
      ∀a∈Icc η (1-η),let y:=signedError ν n P a+annularDrift P ν n A η a
      gap P ν n A η a 0 1-C*relaxed n p≤y ∧ y≤gap P ν n A η a 1 0+C*relaxed n p:=by
  obtain ⟨J,T,jp,tp,G⟩:=deterministic_cube h.moment h.lower
    (h.lower.trans_le h.ordered) h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨L,Y,lp,_,loc⟩:=centered_local h
  obtain ⟨C,S,cp,_,mse⟩:=actual_mse h
  have ep:=h.eta_pos
  refine ⟨J+(2/η)*L+(1+2/η)*(2/(η/2)^2)*C,max T (max Y S),by positivity,
    tp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P A data fac a ha
  have ok:=correct (n:=n) P A data.std fac ep ha
  have ap:=ep.trans_le ha.1
  have au:a<1:=by linarith [ha.2]
  have g:=G n p P A (data.restrict (le_max_left ..)) fac (zeroAt A a)
  change |_-curve A (zeroAt A a)|≤_ at g
  rw [ok.1] at g
  have u (s:ℝ):=loc n p P A (data.restrict ((le_max_left ..).trans (le_max_right ..))) fac
    (cube s) (cube_test p s) (zeroAt A a)
  simp only [ok.1] at u
  have v:=mse n p P A (data.restrict ((le_max_right ..).trans (le_max_right ..))) fac
  have z:=missing_mean P ν ok ep ha v
  have b:=signed_bias P ν A (annulus A η a) ap au g u
  rw [drift_eq,mass A ep] at b
  have l:=signed_integral P ν ok ep ap au
  have m:=mul_le_mul_of_nonneg_left z (by positivity:0≤1+2/η)
  dsimp only at l ⊢
  constructor <;>linarith only [l.1,l.2,(abs_le.mp b).1,(abs_le.mp b).2,m]

def FiniteComparison (ν:ProbabilityMeasure ℝ)(η β M κ K b ρ:ℝ):Prop:=
  ∃ (S L:ℝ),0<S ∧ 0<L ∧ ∀ (n p:ℕ)[NeZero n][NeZero p], (p:ℝ)≤exp ((n:ℝ)^β) →
    ∀ (P:RowLaw p)(A:Factor p), Data S M κ K b ρ n P →
    (∀i j,(∑l,A i l*A j l)=correl P i j) →
    ∀a∈Icc η (1-η),
      annularDrift P ν n A η a-L*relaxed n p≤gap P ν n A η a 0 1 ∧
      gap P ν n A η a 1 0≤annularDrift P ν n A η a+L*relaxed n p

theorem relaxed_of_finite (h:Parameters ν B η β M κ K b ρ)
    (f:FiniteComparison ν η β M κ K b ρ):
    Upper relaxed ν η β M κ K b ρ:=by
  obtain ⟨S,L,sp,lp,H⟩:=f
  obtain ⟨C,T,cp,_,g⟩:=annular_sandwich h
  refine ⟨L+C,max S T,add_pos lp cp,sp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp dim P data
  obtain ⟨A,fac⟩:=Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
  apply (uniform_iff h.eta_pos h.eta_lt _).mpr
  intro a ha
  obtain ⟨l,r⟩:=H n p dim P A (data.restrict (le_max_left ..)) fac a ha
  have v:=g n p P A (data.restrict (le_max_right ..)) fac a ha
  dsimp only at v
  exact abs_le.mpr ⟨by linarith only [v.1,l],by linarith only [v.2,r]⟩

end SelfNormalized.WildCube.RankFit
end
end
