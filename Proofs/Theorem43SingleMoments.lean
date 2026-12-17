import Theorem43SingleProgress
import OrdinaryWildThreeHalves

/-!
# Theorem 4.3. Single wild bootstrap for the absolute maximum

All results concern one ordinary wild resampling step. The two independent
multiplier vectors in the proof of the second moment have identical
conditioning data. They are never nested. Population laws, the actual
centered resample, exact left quantiles and the central coverage criterion
are defined in the companion project.

The main namespace is SelfNormalized.WildCube.Replica. Write L = 1 + log p
and R = (L³ + L² (1 + log n)⁵) / n, defined by WildCube.relaxed.

* pair_rate controls the first two raw moments via a joint rectangle.
* actual_mse proves O(R) for the mean-square error of the centered CDF.
* coverage_all proves O(R^(1/3)) for the coverage error without a
  restriction on dimension. consistent gives uniform first-order validity.
* rank_error proves O(√R) for expected absolute Gaussian rank displacement.
* normal_coverage gives O(√R) coverage for independent standard normals.
* second_order_if still requires Remaining. The second-order coverage
  assertion and the signed Gaussian limit are not proved in this file.
-/

/-! ## Oscillation -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

/-! # Cramér contraction by a common scalar multiplier -/

def wave (v : ℝ) := Complex.exp ((v:ℂ)*Complex.I)

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave,add_mul,Complex.exp_add]

theorem wave_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (mf : Measurable f) :
    Integrable (fun x => wave (f x)) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono' ((show Measurable (fun x => wave (f x)) by unfold wave; fun_prop).aestronglyMeasurable)
  exact ae_of_all _ fun x => (wave_norm _).le

theorem wave_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) :
    ‖∫ x, wave (f x) ∂μ‖ ≤ 1 := by
  have H := norm_integral_le_of_norm_le (μ:=μ) (f:=fun x => wave (f x))
    (integrable_const (μ:=μ) (1:ℝ)) (ae_of_all _ fun x => (wave_norm (f x)).le)
  simpa using H

theorem wave_shift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (c : ℝ) :
    ‖∫ x, wave (f x + c) ∂μ‖ = ‖∫ x, wave (f x) ∂μ‖ := by
  simp_rw [wave_add]
  rw [integral_mul_const,norm_mul,wave_norm,mul_one]

def damp (ν : ProbabilityMeasure ℝ) (a b : ℝ) : ℂ :=
  ∫ w : ℝ, wave (a*w + b*w^2) ∂(ν : Measure ℝ)

theorem damp_le (ν : ProbabilityMeasure ℝ) (a b : ℝ) :
    ‖damp ν a b‖ ≤ 1 := wave_bound _ _

def Damping (ν : ProbabilityMeasure ℝ) (d : ℝ) : Prop :=
  ∀ a b : ℝ, ‖damp ν a b‖ ≤ 1-d*(1-cos (a+b))

theorem damping_exists (hac : (ν : Measure ℝ) ≪ volume) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ Damping ν d := by
  obtain ⟨c,cp,gap⟩ := WildFitted.cubic_uniform_gap (ν : Measure ℝ) hac
  refine ⟨min (c/4) 1,lt_min (by positivity) zero_lt_one,min_le_right ..,?_⟩
  intro a b
  have G := gap a b 0
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Cramer.phi,
    WildFitted.cubicPhase,zero_mul] at G
  change c*min 1 (a^2+b^2) ≤ 1 - ‖damp ν a b‖^2 at G
  have co : 1-cos (a+b) ≤ 2*min 1 (a^2+b^2) := by
    rcases le_total 1 (a^2+b^2) with h|h
    · rw [min_eq_left h]
      linarith [neg_one_le_cos (a+b)]
    · rw [min_eq_right h]
      let y := (a+b)/2
      have id : 1 - cos (a+b) = 2*(sin y)^2 := by
        have t := cos_two_mul' y
        rw [show 2*y=a+b by unfold y; ring] at t
        linarith [sin_sq_add_cos_sq y]
      have q := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x:=y)) 2
      rw [sq_abs,sq_abs] at q
      rw [id]
      unfold y at q
      nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  have cc := mul_le_mul_of_nonneg_left co cp.le
  have low := mul_le_mul_of_nonneg_right (min_le_left (c/4) 1)
    (sub_nonneg.mpr (cos_le_one (a+b)))
  linarith only [low,cc,G,show 0 ≤ (‖damp ν a b‖-1)^2 from sq_nonneg _]

theorem averaged_damping {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℝ} (dp : 0 < d) (driver : Damping ν d)
    (A B : Ω → ℝ) (mA : Measurable A) (mB : Measurable B) (f : Ω → ℂ)
    (major : ∀ x, ‖f x‖ ≤ ‖damp ν (A x) (B x)‖)
    (gap : ‖∫ x, wave (A x + B x) ∂μ‖ ≤ ρ) :
    ‖∫ x, f x ∂μ‖ ≤ 1 - d*(1-ρ) := by
  have hi := wave_int (μ:=μ) (show Measurable (fun x => A x + B x) by fun_prop)
  have eq : (∫ x, wave (A x+B x) ∂μ).re = ∫ x, cos (A x+B x) ∂μ := by
    simpa only [wave,RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using
      (integral_re hi).symm
  have realpart := (Complex.re_le_norm _).trans gap
  rw [eq] at realpart
  have ci : Integrable (fun x => cos (A x+B x)) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' ((continuous_cos.measurable.comp (mA.add mB)).aestronglyMeasurable)
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  have di : Integrable (fun x => 1-cos (A x+B x)) μ := (integrable_const _).sub ci
  have bi : Integrable (fun x => 1-d*(1-cos (A x+B x))) μ :=
    (integrable_const _).sub (di.const_mul d)
  apply (norm_integral_le_of_norm_le (f:=f) bi
    (ae_of_all _ fun x => (major x).trans (driver _ _))).trans
  rw [integral_sub (integrable_const _) (di.const_mul _),integral_const_mul,
    integral_sub (integrable_const _) ci,integral_const,measureReal_univ_eq_one,one_smul]
  linarith only [mul_le_mul_of_nonneg_left realpart dp.le]
end SelfNormalized.WildCube.Replica
end
end

/-! ## Paired Phase -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

def lin (I : Finset (Fin p)) (u x : Vec p) := ∑ i ∈ I, u i*x i
def quad (I : Finset (Fin p)) (v x : Vec p) := ∑ i ∈ I, v i*(x i)^2
def size (I : Finset (Fin p)) (u v : Vec p) := ∑ i ∈ I, ((u i)^2+(v i)^2)
def transform (P : RowLaw p) (I : Finset (Fin p)) (u v : Vec p) :=
  ‖∫ x, wave (lin I u x + quad I v x) ∂(P : Measure (Vec p))‖

theorem phase_norm (P : RowLaw p) (I : Finset (Fin p)) (u v : Vec p) :
    ‖∫ x, Complex.exp (Complex.I * ((∑ j ∈ I, (u j*x j + v j*((x j)^2-1))) : ℝ))
      ∂(P : Measure (Vec p))‖ = transform P I u v := by
  have eq (x : Vec p) :
      Complex.exp (Complex.I * ((∑ j ∈ I, (u j*x j + v j*((x j)^2-1))) : ℝ)) =
        wave (lin I u x + quad I v x + (-(∑ j ∈ I, v j))) := by
    rw [wave,mul_comm Complex.I]
    simp only [lin,quad,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [← sub_eq_add_neg,add_sub_assoc]
  simp_rw [eq]
  exact wave_shift _ (fun x => lin I u x+quad I v x) _

def pairBase (P : RowLaw p) (ν : ProbabilityMeasure ℝ) :=
  (P : Measure (Vec p)).prod ((ν : Measure ℝ).prod (ν : Measure ℝ))

instance (P : RowLaw p) (ν : ProbabilityMeasure ℝ) :
    IsProbabilityMeasure (pairBase P ν) := by unfold pairBase; infer_instance

def join (z : Vec p × (ℝ × ℝ)) : Vec (p+p) :=
  Fin.append (fun i => z.1 i*z.2.1) (fun i => z.1 i*z.2.2)

theorem join_meas : Measurable (join (p:=p)) := by
  apply measurable_pi_lambda
  intro i
  induction i using Fin.addCases with
  | left i => simp only [join,Fin.append_left]; fun_prop
  | right i => simp only [join,Fin.append_right]; fun_prop

def pairLaw (P : RowLaw p) (ν : ProbabilityMeasure ℝ) : RowLaw (p+p) :=
  ⟨(pairBase P ν).map join, isProbabilityMeasure_map join_meas.aemeasurable⟩

def part {q : ℕ} (I : Finset (Fin q)) (e : Fin p → Fin q) :=
  Finset.univ.filter (fun i => e i ∈ I)

theorem part_card {q : ℕ} (I : Finset (Fin q)) (e : Fin p → Fin q) (he : Function.Injective e) :
    (part I e).card ≤ I.card := Finset.card_le_card_of_injOn e
      (fun _ h => (Finset.mem_filter.mp h).2) he.injOn

theorem split_sum (I : Finset (Fin (p+p))) (f : Fin (p+p) → ℝ) :
    (∑ i ∈ I, f i) = (∑ j ∈ part I (Fin.castAdd p), f (Fin.castAdd p j)) +
      ∑ j ∈ part I (Fin.natAdd p), f (Fin.natAdd p j) := by
  have e : (Finset.univ.filter (fun i => i ∈ I)) = I := by ext; simp
  calc
    _ = ∑ i : Fin (p+p), if i ∈ I then f i else 0 := by rw [← Finset.sum_filter,e]
    _ = _ := by rw [Fin.sum_univ_add]; simp only [part,Finset.sum_filter]

def block {ν : ProbabilityMeasure ℝ} (I : Finset (Fin (p+p))) (u v : Vec (p+p)) (e : Fin p → Fin (p+p)) (x : Vec p) :=
  damp ν (lin (part I e) (u ∘ e) x) (quad (part I e) (v ∘ e) x)

theorem at_row (ν : ProbabilityMeasure ℝ) (I : Finset (Fin (p+p))) (u v : Vec (p+p)) (x : Vec p) :
    (∫ w : ℝ × ℝ, wave (lin I u (join (x,w)) + quad I v (join (x,w)))
      ∂(ν : Measure ℝ).prod (ν : Measure ℝ)) =
    block (ν:=ν) I u v (Fin.castAdd p) x * block (ν:=ν) I u v (Fin.natAdd p) x := by
  let l : Fin p → Fin (p+p) := Fin.castAdd p
  let r : Fin p → Fin (p+p) := Fin.natAdd p
  let L := fun e : Fin p → Fin (p+p) => lin (part I e) (u ∘ e) x
  let Q := fun e : Fin p → Fin (p+p) => quad (part I e) (v ∘ e) x
  have eq (w : ℝ × ℝ) : lin I u (join (x,w)) + quad I v (join (x,w)) =
      (L l*w.1+Q l*w.1^2) + (L r*w.2+Q r*w.2^2) := by
    unfold lin quad
    rw [split_sum,split_sum I (fun i => v i * (join (x,w) i)^2)]
    simp only [L,Q,l,r,lin,quad,join,Function.comp_apply,Fin.append_left,
      Fin.append_right,Finset.sum_mul,mul_pow,← mul_assoc]
    ring
  have ex (w : ℝ × ℝ) := wave_add (L l*w.1+Q l*w.1^2) (L r*w.2+Q r*w.2^2)
  simp_rw [eq,ex]
  exact integral_prod_mul (μ:=(ν : Measure ℝ)) (ν:=(ν : Measure ℝ))
    (fun w => wave (L l*w+Q l*w^2)) (fun w => wave (L r*w+Q r*w^2))

theorem paired_transform (P : RowLaw p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin (p+p))) (u v : Vec (p+p)) :
    transform (pairLaw P ν) I u v =
      ‖∫ x, block (ν:=ν) I u v (Fin.castAdd p) x * block (ν:=ν) I u v (Fin.natAdd p) x
         ∂(P : Measure (Vec p))‖ := by
  let f := fun y => lin I u y + quad I v y
  have mf : Measurable f := by unfold f lin quad; fun_prop
  have it := wave_int (μ:=pairBase P ν) (mf.comp join_meas)
  change ‖∫ y, wave (f y) ∂(pairBase P ν).map join‖ = _
  rw [integral_map join_meas.aemeasurable
    ((show Measurable (fun y => wave (f y)) by unfold wave; fun_prop).aestronglyMeasurable)]
  unfold pairBase at *
  simp only [Function.comp_apply] at it
  rw [integral_prod _ it]
  simp only [Function.comp_apply,f,at_row]
end SelfNormalized.WildCube.Replica
end
end

/-! ## Paired Gap -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

/-- Transfer a projected Cramér gap to a block of two multiplier copies.
The projection size is unchanged, even if both copies use the same columns. -/
theorem pair_gap {d : ℝ} (dp : 0 < d) (drv : Damping ν d) (bp : 0 < b)
    (gap : projectedGap P m b ρ) :
    projectedGap (pairLaw P ν) m (2*b) (1-d*(1-ρ)) := by
  intro I _ im u v high
  rw [phase_norm,paired_transform]
  let l : Fin p → Fin (p+p) := Fin.castAdd p
  let r : Fin p → Fin (p+p) := Fin.natAdd p
  let Z := fun x => block (ν:=ν) I u v l x * block (ν:=ν) I u v r x
  let power := fun e : Fin p → Fin (p+p) => size (part I e) (u ∘ e) (v ∘ e)
  have pick (e : Fin p → Fin (p+p)) (ei : Function.Injective e) (big : b^2 ≤ power e)
      (dominates : ∀ x, ‖Z x‖ ≤ ‖block (ν:=ν) I u v e x‖) :
      ‖∫ x, Z x ∂(P : Measure (Vec p))‖ ≤ 1-d*(1-ρ) := by
    have ne : (part I e).Nonempty := by
      by_contra empty
      have zero := Finset.not_nonempty_iff_eq_empty.mp empty
      simp only [power,size,zero,Finset.sum_empty] at big
      exact (not_le.mpr (sq_pos_of_pos bp)) big
    have tr := gap (part I e) ne ((part_card I e ei).trans im) (u ∘ e) (v ∘ e) big
    rw [phase_norm] at tr
    exact averaged_damping dp drv (lin (part I e) (u ∘ e)) (quad (part I e) (v ∘ e))
      (by unfold lin; fun_prop) (by unfold quad; fun_prop) Z dominates tr
  rw [split_sum] at high
  change (2*b)^2 ≤ power l + power r at high
  by_cases hl : b^2 ≤ power l
  · apply pick l (by intro i j h; exact Fin.ext (congrArg (fun i : Fin (p+p) => i.val) h)) hl
    intro x
    unfold Z
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (damp_le ..)
  · have hr : b^2 ≤ power r := by nlinarith [sq_nonneg b]
    have ri : Function.Injective r := by
      intro i j h
      apply Fin.ext
      have h' : p+i.val = p+j.val := congrArg Fin.val h
      omega
    apply pick r ri hr
    intro x
    unfold Z
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (damp_le ..)
end SelfNormalized.WildCube.Replica
end
end

/-! ## Pair Inputs -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

abbrev BiWeight (ν : ProbabilityMeasure ℝ) := (ν : Measure ℝ).prod (ν : Measure ℝ)

theorem cov_calc (P : RowLaw p) (ν : ProbabilityMeasure ℝ)
    (i j : Fin (p+p)) (k l : Fin p) (f g : ℝ × ℝ → ℝ)
    (fi : ∀ z : Vec p × (ℝ × ℝ), join z i = z.1 k * f z.2)
    (gj : ∀ z : Vec p × (ℝ × ℝ), join z j = z.1 l * g z.2) :
    correl (pairLaw P ν) i j =
      correl P k l * (∫ w, f w * g w ∂BiWeight ν) := by
  have eq (z : Vec p × (ℝ × ℝ)) : join z i * join z j =
      (z.1 k*z.1 l)*(f z.2*g z.2) := by rw [fi,gj]; ring
  change (∫ y, y i*y j ∂(pairBase P ν).map join) = _
  rw [integral_map join_meas.aemeasurable
    ((show Measurable (fun y : Vec (p+p) => y i*y j) by fun_prop).aestronglyMeasurable)]
  simp_rw [eq]
  exact integral_prod_mul (μ:=(P : Measure (Vec p))) (ν:=BiWeight ν)
    (fun x => x k*x l) (fun w => f w*g w)

theorem blocks (P : RowLaw p) (hm : matching ν B) (i j : Fin p) :
    correl (pairLaw P ν) (Fin.castAdd p i) (Fin.castAdd p j) = correl P i j ∧
    correl (pairLaw P ν) (Fin.natAdd p i) (Fin.natAdd p j) = correl P i j ∧
    correl (pairLaw P ν) (Fin.castAdd p i) (Fin.natAdd p j) = 0 ∧
    correl (pairLaw P ν) (Fin.natAdd p i) (Fin.castAdd p j) = 0 := by
  have l (k : Fin p) (z : Vec p × (ℝ × ℝ)) :
      join z (Fin.castAdd p k) = z.1 k * z.2.1 := Fin.append_left _ _ _
  have r (k : Fin p) (z : Vec p × (ℝ × ℝ)) :
      join z (Fin.natAdd p k) = z.1 k * z.2.2 := Fin.append_right _ _ _
  have unit := hm.2.2.2.1
  have zero := hm.2.2.1
  have first : (∫ z, z.1*z.1 ∂BiWeight ν) = 1 := by
    simp_rw [← sq]
    rw [BiWeight,integral_fun_fst (fun w : ℝ => w^2),measureReal_univ_eq_one,one_smul,unit]
  have second : (∫ z, z.2*z.2 ∂BiWeight ν) = 1 := by
    simp_rw [← sq]
    rw [BiWeight,integral_fun_snd (fun w : ℝ => w^2),measureReal_univ_eq_one,one_smul,unit]
  have cross : (∫ z, z.1*z.2 ∂BiWeight ν) = 0 := by
    rw [BiWeight,integral_prod_mul (fun w : ℝ => w) (fun w : ℝ => w),zero,mul_zero]
  have back : (∫ z, z.2*z.1 ∂BiWeight ν) = 0 := by simp_rw [mul_comm]; exact cross
  rw [cov_calc P ν _ _ i j Prod.fst Prod.fst (l i) (l j),
    cov_calc P ν _ _ i j Prod.snd Prod.snd (r i) (r j),
    cov_calc P ν _ _ i j Prod.fst Prod.snd (l i) (r j),
    cov_calc P ν _ _ i j Prod.snd Prod.fst (r i) (l j)]
  simp only [first,second,cross,back,mul_one,mul_zero,and_self]

theorem pair_standard (std : standardRows P) (hm : matching ν B) :
    standardRows (pairLaw P ν) := by
  intro i
  constructor
  · change (∫ y, y i ∂(pairBase P ν).map join) = 0
    rw [integral_map join_meas.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    induction i using Fin.addCases with
    | left k =>
      simp only [join,Fin.append_left,pairBase]
      rw [integral_prod_mul (fun x : Vec p => x k) (fun w : ℝ × ℝ => w.1),(std k).1,zero_mul]
    | right k =>
      simp only [join,Fin.append_right,pairBase]
      rw [integral_prod_mul (fun x : Vec p => x k) (fun w : ℝ × ℝ => w.2),(std k).1,zero_mul]
  · induction i using Fin.addCases with
    | left k => exact (blocks P hm k k).1.trans (std k).2
    | right k => exact (blocks P hm k k).2.1.trans (std k).2

theorem pair_fourth (mom : momentBound P 4 M) (hm : matching ν B) (mp : 0 ≤ M) :
    momentBound (pairLaw P ν) 4 (M*B^4) := by
  have bd := hm.2.1
  have wi : Integrable (fun w : ℝ => |w|^4) (ν : Measure ℝ) := by
    apply (integrable_const (μ:=(ν : Measure ℝ)) (B^4)).mono'
      (show Measurable (fun w : ℝ => |w|^4) by fun_prop).aestronglyMeasurable
    filter_upwards [bd] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |w|^4)]
    exact pow_le_pow_left₀ (abs_nonneg _) hw _
  have wb : (∫ w : ℝ, |w|^4 ∂(ν : Measure ℝ)) ≤ B^4 := by
    have eq := integral_mono_ae wi (integrable_const (μ:=(ν : Measure ℝ)) (B^4))
      (by filter_upwards [bd] with w hw; exact pow_le_pow_left₀ (abs_nonneg _) hw _)
    simpa using eq
  have power (x : ℝ) : |x|^(4:ℝ) = |x|^(4:ℕ) := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have input (i : Fin p) : Integrable (fun x => |x i|^4) (P : Measure (Vec p)) ∧
      (∫ x, |x i|^4 ∂(P : Measure (Vec p))) ≤ M := by
    simpa only [power] using mom i
  intro i
  have mh : Measurable (fun y : Vec (p+p) => |y i|^(4:ℕ)) := by fun_prop
  change Integrable _ ((pairBase P ν).map join) ∧ (∫ y, _ ∂(pairBase P ν).map join) ≤ _
  simp only [power]
  rw [integrable_map_measure mh.aestronglyMeasurable join_meas.aemeasurable,
      integral_map join_meas.aemeasurable mh.aestronglyMeasurable]
  have pos := integral_nonneg (f:=fun w : ℝ => |w|^4) (μ:=(ν : Measure ℝ)) (fun w => show 0 ≤ |w|^4 by positivity)
  have w1 : Integrable (fun w : ℝ × ℝ => |w.1|^4) (BiWeight ν) := by
    simpa only [mul_one] using wi.mul_prod (integrable_const (μ:=(ν : Measure ℝ)) (1:ℝ))
  have w2 : Integrable (fun w : ℝ × ℝ => |w.2|^4) (BiWeight ν) := by
    simpa only [one_mul] using (integrable_const (μ:=(ν : Measure ℝ)) (1:ℝ)).mul_prod wi
  induction i using Fin.addCases with
  | left k =>
    simp only [Function.comp_def,join,Fin.append_left,abs_mul,mul_pow,pairBase]
    refine ⟨(input k).1.mul_prod w1,?_⟩
    rw [integral_prod_mul (fun x : Vec p => |x k|^4) (fun w : ℝ × ℝ => |w.1|^4),
        integral_fun_fst (fun w : ℝ => |w|^4),measureReal_univ_eq_one,one_smul]
    exact mul_le_mul (input k).2 wb pos mp
  | right k =>
    simp only [Function.comp_def,join,Fin.append_right,abs_mul,mul_pow,pairBase]
    refine ⟨(input k).1.mul_prod w2,?_⟩
    rw [integral_prod_mul (fun x : Vec p => |x k|^4) (fun w : ℝ × ℝ => |w.2|^4),
        integral_fun_snd (fun w : ℝ => |w|^4),measureReal_univ_eq_one,one_smul]
    exact mul_le_mul (input k).2 wb pos mp
end SelfNormalized.WildCube.Replica
end
end

/-! ## Pair Matrix -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

theorem pair_spectrum (spec : spectralBounds P κ K) (hm : matching ν B) :
    spectralBounds (pairLaw P ν) κ K := by
  intro z
  have ll (i j : Fin p) := (blocks P hm i j).1
  have rr (i j : Fin p) := (blocks P hm i j).2.1
  have lr (i j : Fin p) := (blocks P hm i j).2.2.1
  have rl (i j : Fin p) := (blocks P hm i j).2.2.2
  have h := spec (fun i => z (Fin.castAdd p i))
  have g := spec (fun i => z (Fin.natAdd p i))
  simp only [Fin.sum_univ_add,ll,rr,lr,rl,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add,
    mul_add]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

def twin (A : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin (p+p)) (Fin (p+p)) ℝ :=
  Fin.append (fun i => Fin.append (A i) (0 : Vec p)) (fun i => Fin.append (0 : Vec p) (A i))

theorem twin_factor {A : Matrix (Fin p) (Fin p) ℝ} (hm : matching ν B)
    (fac : ∀ i j, (∑ l, A i l * A j l) = correl P i j) (i j : Fin (p+p)) :
    (∑ l, twin A i l * twin A j l) = correl (pairLaw P ν) i j := by
  have ll (i j : Fin p) := (blocks P hm i j).1
  have rr (i j : Fin p) := (blocks P hm i j).2.1
  have lr (i j : Fin p) := (blocks P hm i j).2.2.1
  have rl (i j : Fin p) := (blocks P hm i j).2.2.2
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.sum_univ_add,twin,Fin.append_left,Fin.append_right,Pi.zero_apply,mul_zero,
      zero_mul,Finset.sum_const_zero,add_zero,zero_add,fac,ll,rr,lr,rl]

def stack (z : Vec p × Vec p) : Vec (p+p) := Fin.append z.1 z.2

theorem twin_action (A : Matrix (Fin p) (Fin p) ℝ) (z : Vec p × Vec p) :
    (twin A).mulVec (stack z) = stack (A.mulVec z.1,A.mulVec z.2) := by
  funext i
  induction i using Fin.addCases <;>
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_add,twin,stack,Fin.append_left,
      Fin.append_right,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,zero_add]

theorem stack_eq (x y : Vec p) (t : ℝ) :
    stack (x,y) ∈ cube t ↔ x ∈ cube t ∧ y ∈ cube t := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [stack,Fin.append_left] using h (Fin.castAdd p i),
      fun i => by simpa only [stack,Fin.append_right] using h (Fin.natAdd p i)⟩
  · rintro ⟨hx,hy⟩ i
    induction i using Fin.addCases with
    | left j => simpa only [stack,Fin.append_left] using hx j
    | right j => simpa only [stack,Fin.append_right] using hy j

open ShiftedInversion in
theorem stack_gaussian (p : ℕ) :
    MeasurePreserving (stack (p:=p)) ((freq p).prod (freq p)) (freq (p+p)) := by
  let e : Fin p ⊕ Fin p ≃ Fin (p+p) := finSumFinEquiv
  let f := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin p => ℝ)
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin (p+p) => ℝ) e
  have eq : stack (p:=p) = g ∘ f.symm := by
    funext z i
    have eval (j : Fin p ⊕ Fin p) : (g (f.symm z)) (e j) = f.symm z j :=
      MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin (p+p) => ℝ) e (f.symm z) j
    induction i using Fin.addCases with
    | left j =>
      rw [stack,Fin.append_left]
      exact (eval (Sum.inl j)).symm
    | right j =>
      rw [stack,Fin.append_right]
      exact (eval (Sum.inr j)).symm
  rw [eq]
  exact (measurePreserving_piCongrLeft (fun _ : Fin (p+p) => gaussianReal 0 1) e).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin p ⊕ Fin p => gaussianReal 0 1))

theorem curve_twin (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    curve (twin A) t = (curve A t)^2 := by
  have mb (k : ℕ) := RowCoefficient.rectangleMeas (cube_rectangle (p:=k) t)
  have mA {k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ) : Measurable T.mulVec := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have pre : stack ⁻¹' ((twin A).mulVec ⁻¹' cube t) =
      (A.mulVec ⁻¹' cube t) ×ˢ (A.mulVec ⁻¹' cube t) := by
    ext z
    simp only [mem_preimage,twin_action,stack_eq,mem_prod]
  have eq := congrArg ENNReal.toReal ((stack_gaussian p).measure_preimage
    ((mb _).preimage (mA (twin A))).nullMeasurableSet)
  rw [curve_law,curve_law,ProjectedSandwich.factorLaw,ProjectedSandwich.factorLaw,
    map_measureReal_apply (mA _) (mb _),map_measureReal_apply (mA _) (mb _)]
  rw [← measureReal_def,← measureReal_def,pre,measureReal_prod_prod] at eq
  exact eq.symm.trans (sq _).symm
end SelfNormalized.WildCube.Replica
end
end

/-! ## Rectangle Product -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

/-- A pair of tests on two blocks of the same row law. -/
def tensor (S T : Set (Vec p)) : Set (Vec (p+p)) :=
  {z | (fun i => z (Fin.castAdd p i)) ∈ S ∧ (fun i => z (Fin.natAdd p i)) ∈ T}

theorem stack_tensor (x y : Vec p) (S T : Set (Vec p)) :
    stack (x,y) ∈ tensor S T ↔ x ∈ S ∧ y ∈ T := by
  simp only [stack,tensor,mem_setOf_eq,Fin.append_left,Fin.append_right]

structure Test (S : Set (Vec p)) : Prop where
  rect : isRectangle S
  even : ∀ x, -x ∈ S ↔ x ∈ S

theorem cube_test (p : ℕ) (t : ℝ) : Test (p:=p) (cube t) :=
  ⟨cube_rectangle _,fun x => by simp [cube]⟩

theorem all_test (p : ℕ) : Test (p:=p) univ := by
  refine ⟨⟨fun _ => univ,fun _ => inferInstance,?_⟩,by simp⟩
  ext; simp

theorem tensor_test {S T : Set (Vec p)} (s : Test S) (t : Test T) : Test (tensor S T) := by
  constructor
  · obtain ⟨I,hI,eI⟩ := s.rect
    obtain ⟨J,hJ,eJ⟩ := t.rect
    refine ⟨Fin.append I J,?_,?_⟩
    · intro i
      induction i using Fin.addCases with
      | left j => rw [Fin.append_left]; exact hI j
      | right j => rw [Fin.append_right]; exact hJ j
    · ext x
      simp only [tensor,eI,eJ,mem_setOf_eq]
      constructor
      · rintro ⟨hl,hr⟩ i
        induction i using Fin.addCases with
        | left j => rw [Fin.append_left]; exact hl j
        | right j => rw [Fin.append_right]; exact hr j
      · intro h
        exact ⟨fun j => by simpa only [Fin.append_left] using h (Fin.castAdd p j),
          fun j => by simpa only [Fin.append_right] using h (Fin.natAdd p j)⟩
  · intro z
    exact and_congr (s.even (fun i => z (Fin.castAdd p i))) (t.even (fun i => z (Fin.natAdd p i)))

def G (A : Matrix (Fin p) (Fin p) ℝ) (S : Set (Vec p)) :=
  (ProjectedSandwich.factorLaw A).real S

theorem G_eq (A : Matrix (Fin p) (Fin p) ℝ) {S : Set (Vec p)} (s : Test S) :
    G A S = gaussianBoundary A S 0 :=
  ProjectedSandwich.factorLaw_boundary _ _ (RowCoefficient.rectangleMeas s.rect)

theorem G_tensor (A : Matrix (Fin p) (Fin p) ℝ) {S T : Set (Vec p)}
    (s : Test S) (t : Test T) : G (twin A) (tensor S T) = G A S * G A T := by
  have ms := RowCoefficient.rectangleMeas s.rect
  have mt := RowCoefficient.rectangleMeas t.rect
  have mb := RowCoefficient.rectangleMeas (tensor_test s t).rect
  have mA {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ) : Measurable D.mulVec := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have pre : stack ⁻¹' ((twin A).mulVec ⁻¹' tensor S T) =
      (A.mulVec ⁻¹' S) ×ˢ (A.mulVec ⁻¹' T) := by
    ext z
    simp only [mem_preimage,twin_action,stack_tensor,mem_prod]
  have eq := congrArg ENNReal.toReal ((stack_gaussian p).measure_preimage
    (mb.preimage (mA (twin A))).nullMeasurableSet)
  unfold G ProjectedSandwich.factorLaw
  rw [map_measureReal_apply (mA _) mb,map_measureReal_apply (mA _) ms,map_measureReal_apply (mA _) mt]
  rw [← measureReal_def,← measureReal_def,pre,measureReal_prod_prod] at eq
  exact eq.symm

theorem raw_expansion (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (n : ℕ) {S : Set (Vec p)} (s : Test S) :
    expansion P A S 2 n = G A S := by
  have odd := CoefficientParity.oddCoefficient_zero P A s.even 2 0
  simp only [Nat.mul_zero,zero_add] at odd
  rw [expansion_two_terms,odd,mul_zero,add_zero,G_eq A s]
end SelfNormalized.WildCube.Replica
end
end

/-! ## Raw Moments -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

/-- The exact probability before subtracting the sample mean. This is an
auxiliary quantity in the proof. It is not the algorithm's fitted CDF. -/
def rawRoot (x : Rows n p) (w : Vec n) : Vec p := fun j => component (weighted x w) j

def rawProb (ν : ProbabilityMeasure ℝ) (S : Set (Vec p)) (x : Rows n p) : ℝ :=
  (Gaussian.weights ν n).real {w | rawRoot x w ∈ S}

def rawCDF (ν : ProbabilityMeasure ℝ) (t : ℝ) (x : Rows n p) :=
  rawProb ν (cube t) x

theorem raw_meas :
    Measurable (fun z : Rows n p × Vec n => rawRoot z.1 z.2) := by
  apply measurable_pi_lambda
  intro j
  have w : Measurable (fun z : Rows n p × Vec n => weighted z.1 z.2) := by
    unfold weighted; fun_prop
  exact (component_measurable j).comp w

theorem rawProb_int (P : RowLaw p) (ν : ProbabilityMeasure ℝ) (n : ℕ)
    {S : Set (Vec p)} (s : Test S) : Integrable (rawProb ν S) (sample P n) := by
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  exact (Gaussian.slice (sample P n) (Gaussian.weights ν n) _
    ((RowCoefficient.rectangleMeas s.rect).preimage raw_meas)).1

def copies (z : Rows n p × (Vec n × Vec n)) : Rows n (p+p) :=
  fun i => join (z.1 i,(z.2.1 i,z.2.2 i))

theorem copies_law (P : RowLaw p) (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    MeasurePreserving copies ((sample P n).prod
      ((Gaussian.weights ν n).prod (Gaussian.weights ν n))) (sample (pairLaw P ν) n) := by
  have a := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => (ν : Measure ℝ)) (fun _ => (ν : Measure ℝ))
  have b := measurePreserving_arrowProdEquivProdArrow (Vec p) (ℝ × ℝ) (Fin n)
    (fun _ => (P : Measure (Vec p))) (fun _ => BiWeight ν)
  have one := (MeasurePreserving.id (sample P n)).prod
    (a.symm (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)))
  have two := (b.symm (MeasurableEquiv.arrowProdEquivProdArrow (Vec p) (ℝ × ℝ) (Fin n))).comp one
  have three : MeasurePreserving (fun z : Fin n → Vec p × (ℝ × ℝ) => fun i => join (z i))
      (Measure.pi (fun _ : Fin n => pairBase P ν)) (sample (pairLaw P ν) n) := by
    apply measurePreserving_pi
    intro i
    exact ⟨join_meas,rfl⟩
  exact three.comp two

theorem copies_score (z : Rows n p × (Vec n × Vec n)) :
    (fun j => component (copies z) j) = stack (rawRoot z.1 z.2.1,rawRoot z.1 z.2.2) := by
  funext i
  induction i using Fin.addCases <;>
    simp only [stack,rawRoot,component,columnNorm,copies,join,Fin.append_left,Fin.append_right,
      weighted,mul_comm]

/-- A product of two conditional probabilities on the same data equals
a rectangle probability for i.i.d. paired rows, including shared columns. -/
theorem raw_product (n : ℕ) (P : RowLaw p) (ν : ProbabilityMeasure ℝ)
    {S T : Set (Vec p)} (s : Test S) (t : Test T) :
    Integrable (fun x => rawProb ν S x * rawProb ν T x) (sample P n) ∧
    (∫ x, rawProb ν S x * rawProb ν T x ∂sample P n) =
      rectangleMass (pairLaw P ν) n (tensor S T) := by
  let μ := sample P n
  let W := Gaussian.weights ν n
  letI : IsProbabilityMeasure W := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let E := {z : Rows n p × (Vec n × Vec n) | rawRoot z.1 z.2.1 ∈ S ∧ rawRoot z.1 z.2.2 ∈ T}
  let B := {y : Rows n (p+p) | (fun j => component y j) ∈ tensor S T}
  have mb : MeasurableSet B := (RowCoefficient.rectangleMeas (tensor_test s t).rect).preimage
    (measurable_pi_lambda _ (fun j => component_measurable j))
  have eq : copies ⁻¹' B = E := by
    ext z
    simp only [mem_preimage,B,E,mem_setOf_eq,copies_score,stack_tensor]
  have law := (copies_law P ν n).measure_preimage mb.nullMeasurableSet
  rw [eq] at law
  have me : MeasurableSet E := eq ▸ mb.preimage (copies_law P ν n).measurable
  have prod : (fun x : Rows n p => rawProb ν S x * rawProb ν T x) =
      fun x => (W.prod W).real (Prod.mk x ⁻¹' E) := by
    funext x
    let L := {w | rawRoot x w ∈ S}
    let R := {w | rawRoot x w ∈ T}
    change W.real L * W.real R = (W.prod W).real (L ×ˢ R)
    rw [measureReal_prod_prod]
  rw [prod]
  obtain ⟨i,h⟩ := Gaussian.slice μ (W.prod W) E me
  exact ⟨i,h.symm.trans (congrArg ENNReal.toReal law)⟩
end SelfNormalized.WildCube.Replica
end
end

/-! ## Raw Rate -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

/-- Reflection removes the odd coefficient on every centrally symmetric
hyper-rectangle, including a cylinder and the product of two different boxes. -/
theorem symmetric_rate {M κ K b ρ : ℝ}
    (m0 : 0 ≤ M) (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
      (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
      ∀ E, Test E → |rectangleMass P n E - G A E| ≤ C * relaxed n p := by
  have high := (Manuscript.theorem_2_5 2 (by decide) (δ:=1) (by norm_num)
    (by norm_num) m0 kp Kp bp r0 r1).1
  obtain ⟨C,S,cp,sp,H⟩ := AuditRevision.two_term_of_high_order high
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A h fac E e
  have hn := NeZero.pos n
  have hp := NeZero.pos p
  have mom : momentBound P (3+1) M := by norm_num; exact h.fourth
  have bound := H n p hn hp P A h.std mom h.spectrum fac h.gap E e.rect
  rw [raw_expansion P A n e, show (3+1:ℝ)=4 by norm_num,
      show (4+1:ℝ)=(5:ℕ) by norm_num, Real.rpow_natCast] at bound
  have logbound := RowCoefficient.fourthLogCut hn hp
  have pos : 0 ≤ PopulationAssembly.logCut (tailScale n p 4 + (ell p)^3 / n) := by
    unfold PopulationAssembly.logCut
    exact add_nonneg zero_le_one (le_max_left ..)
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ cp.le
  calc
    _ ≤ (ell p)^3 / (n:ℝ) + tailScale n p 4 * (1 + log n)^5 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos logbound 5)
        (show 0 ≤ tailScale n p 4 by rw [RowCoefficient.fourthTail hp]; positivity))
    _ = relaxed n p := by rw [RowCoefficient.fourthTail hp]; unfold relaxed; ring

theorem twice_dim [NeZero n] [NeZero p] : relaxed n (p+p) ≤ 8*relaxed n p := by
  have lp := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast NeZero.pos p)
  have ln := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast NeZero.pos n)
  have dp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have l : ell (p+p) ≤ 2*ell p := by
    unfold ell
    rw [Nat.cast_add,← two_mul,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) dp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have pos : 0 ≤ ell (p+p) := by
    unfold ell
    have h : 1 ≤ ((p+p:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p+p from by have := NeZero.pos p; omega)
    linarith [log_nonneg h]
  unfold relaxed
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have k : 0 ≤ (1+log n)^5 := by positivity
  linarith only [pow_le_pow_left₀ pos l 3,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos l 2) k,
    mul_nonneg (sq_nonneg (ell p)) k]

def PairEstimate (ν : ProbabilityMeasure ℝ) (P : RowLaw p)
    (n : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) (r : ℝ) : Prop :=
  ∀ S T, Test S → Test T →
    |(∫ x, rawProb ν S x * rawProb ν T x ∂sample P n) - G A S * G A T| ≤ r

/-- This is uniform over all dimensions and uses no estimates about the fitted
CDF. Multipliers are common within rows. The original observations are used
before sample-mean subtraction. -/
theorem pair_rate (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
    PairEstimate ν P n A (C * relaxed n p) := by
  obtain ⟨d,dp,du,drv⟩ := damping_exists h.weights.1
  have d0 : 0 ≤ 1-d*(1-ρ) := by
    linarith only [mul_le_mul_of_nonneg_right du (sub_nonneg.mpr h.gap_hi.le),h.gap_lo]
  have d1 : 1-d*(1-ρ) < 1 := sub_lt_self _ (mul_pos dp (sub_pos.mpr h.gap_hi))
  obtain ⟨C,S,cp,sp,pop⟩ := symmetric_rate (mul_nonneg h.moment (show 0 ≤ B^4 by positivity))
    h.lower (h.lower.trans_le h.ordered) (mul_pos (show (0:ℝ)<2 by norm_num) h.freq_pos) d0 d1
  refine ⟨C*8,S,by positivity,sp,?_⟩
  intro n p _ _ P A data fac E T e t
  letI : NeZero (p+p) := ⟨by have := NeZero.pos p; omega⟩
  have joint : Data S (M*B^4) κ K (2*b) (1-d*(1-ρ)) n (pairLaw P ν) :=
    ⟨pair_standard data.std h.weights,pair_fourth data.fourth h.weights h.moment,
      pair_spectrum data.spectrum h.weights,pair_gap dp drv h.freq_pos data.gap⟩
  have res := pop n (p+p) (pairLaw P ν) (twin A) joint (twin_factor h.weights fac)
    _ (tensor_test e t)
  rw [G_tensor A e t] at res
  rw [(raw_product n P ν e t).2]
  exact res.trans ((mul_le_mul_of_nonneg_left twice_dim cp.le).trans_eq (mul_assoc _ _ _).symm)
end SelfNormalized.WildCube.Replica
end
end

/-! ## Raw Bounds -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

theorem PairEstimate.mean {A : Matrix (Fin p) (Fin p) ℝ} {r : ℝ}
    (est : PairEstimate ν P n A r) {S : Set (Vec p)} (s : Test S) :
    |(∫ x, rawProb ν S x ∂sample P n) - G A S| ≤ r := by
  have full (x : Rows n p) : rawProb ν univ x = 1 := by
    change (Gaussian.weights ν n).real {w | rawRoot x w ∈ (univ : Set (Vec p))} = _
    simp only [mem_univ,setOf_true,measureReal_univ_eq_one]
  have g : G A univ = 1 := measureReal_univ_eq_one
  simpa only [full,g,mul_one] using est S univ s (all_test p)

theorem PairEstimate.square {A : Matrix (Fin p) (Fin p) ℝ} {r : ℝ}
    (est : PairEstimate ν P n A r) {S : Set (Vec p)} (s : Test S) :
    (∫ x, (rawProb ν S x-G A S)^2 ∂sample P n) ≤ 3*r := by
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  have ms := est S S s s
  have mean := est.mean s
  have i := (raw_product n P ν s s).1
  have j := rawProb_int P ν n s
  have x0 : 0 ≤ G A S := measureReal_nonneg
  have x1 : G A S ≤ 1 := measureReal_le_one
  have r0 := (abs_nonneg _).trans mean
  have eq (x : Rows n p) :
      (rawProb ν S x-G A S)^2 = rawProb ν S x * rawProb ν S x -
        (2*G A S)*rawProb ν S x + (G A S)^2 := by ring
  have d : Integrable (fun x => rawProb ν S x*rawProb ν S x - (2*G A S)*rawProb ν S x)
      (sample P n) := i.sub (j.const_mul _)
  simp_rw [eq]
  rw [integral_add d (integrable_const _),integral_sub i (j.const_mul _),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  linarith only [(abs_le.mp ms).2,mul_le_mul_of_nonneg_left (abs_le.mp mean).1 x0,
    mul_le_mul_of_nonneg_right x1 r0]

/-- Simultaneous unconditional mean and squared-error estimates for the
auxiliary raw CDF with arbitrary dependent coordinates. -/
theorem before_centering (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → ∀ t : ℝ,
      |(∫ x, rawCDF ν t x ∂sample P n) - curve A t| ≤ C*relaxed n p ∧
      (∫ x, (rawCDF ν t x-curve A t)^2 ∂sample P n) ≤ 3*(C*relaxed n p) := by
  obtain ⟨C,S,cp,sp,H⟩ := pair_rate h
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A data fac t
  have e := H n p P A data fac
  rw [curve_law]
  exact ⟨e.mean (cube_test p t),e.square (cube_test p t)⟩
end SelfNormalized.WildCube.Replica
end
end

/-! ## Deletion -/

section
/-! # Controlling the effect of subtracting the column means
The next lemmas specialize the deletion and affine projection estimates
of the ordinary one-sided proof to a different truncation event.
These thresholds are for the proof only. No observations are clipped.
-/
open Real MeasureTheory ProbabilityTheory Set Finset Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.Move

def width (n p : ℕ) : ℝ := sqrt n / sqrt (logSize n p)

def irregular {n p : ℕ} (j : Fin p) : Set (Rows n p) :=
  {x | omitted (fun i => x i j) (width n p) (width n p) (sqrt n) 2}

def loss (n p : ℕ) (M : ℝ) : ℝ :=
  let t := width n p
  (n:ℝ)*(M/(sqrt n)^4)+((n:ℝ)*((n-1:ℕ):ℝ)/2)*(M/t^4)^2+2*(M/t^2)^2/2^2

theorem general_loss {α : Type*} [MeasurableSpace α] {n p : ℕ} [NeZero n] [NeZero p]
    (P : ProbabilityMeasure α) (X : α → ℝ) (xm : Measurable X)
    (H : Set (Fin n → α)) (hm : MeasurableSet H) {M τ : ℝ}
    (fi : Integrable (fun x => X x^4) (P : Measure α))
    (fourth : (∫ x, X x^4 ∂(P : Measure α)) ≤ M)
    (tn : 0 ≤ τ) (budget : complementBudget P n H τ) :
    (sample P n).real {x | omitted (fun i => X (x i)) (width n p) (width n p) (sqrt n) 2 ∧ x ∈ H}
      ≤ loss n p M*τ := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d := logSize_ge_one n p
  have dp := zero_lt_one.trans_le d
  have wp : 0 < width n p := by unfold width; positivity
  have cap : (width n p)^2/(n:ℝ) ≤ (2:ℝ)/2 := by
    rw [width,div_pow,sq_sqrt np.le,sq_sqrt dp.le,div_self (by norm_num : (2:ℝ) ≠ 0)]
    exact (div_le_one np).mpr (div_le_self np.le d)
  exact omitted_restricted_price P n (NeZero.pos n) X xm H hm M τ 2 _ _ _ budget tn
    (by norm_num) wp wp (by positivity) cap fi fourth

private theorem exact_affine_nonneg {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) (n:ℕ) (A B:α→ℝ) (v:ℝ):
    0≤affineLeaveTwoTail P n A B v:=by
  unfold affineLeaveTwoTail
  apply le_trans (b:=_) _ (Finset.le_sup' _ (mem_univ (∅:Finset (Fin n))))
  simp

private theorem affine_loss {α:Type*} [MeasurableSpace α] {n p:ℕ} [NeZero n] [NeZero p]
    (P:ProbabilityMeasure α) (X A B:α→ℝ) (xm:Measurable X) (am:Measurable A) (bm:Measurable B)
    (center:(Fin n→α)→ℝ) (cm:Measurable center) (v:ℝ) {M:ℝ}
    (fi:Integrable (fun x=>X x^4) (P:Measure α)) (fourth:(∫x,X x^4 ∂(P:Measure α))≤M) :
    (sample P n).real {x|omitted (fun i=>X (x i)) (width n p) (width n p) (sqrt n) 2 ∧
      v≤(partialSN univ (fun i=>A (x i)-center x*B (x i)))^2}
      ≤ loss n p M*affineLeaveTwoTail P n A B v := by
  have hm:MeasurableSet {x:Fin n→α|v≤(partialSN univ (fun i=>A (x i)-center x*B (x i)))^2}:=by
    apply measurableSet_le measurable_const;unfold partialSN;fun_prop
  exact general_loss (p:=p) P X xm _ hm fi fourth (exact_affine_nonneg P n A B v)
    (affine_complement_budget P n A B am bm center v)


def transformed {n p : ℕ} (center : Rows n p → Fin p → ℝ) (x : Rows n p) (w : Vec n) : Rows n p :=
  fun i j => w i * (x i j - center x j)
theorem joint_loss {n p:ℕ} [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (ν:ProbabilityMeasure ℝ) {M κ K:ℝ} (data:dataClass P M κ K) (v:ℝ) (center : Rows n p → Fin p → ℝ) (mc : Measurable center):
    ((sample P n).prod (sample ν n)).real
      {z|∃j:Fin p,z.1∈irregular j ∧ v≤(column (transformed center z.1 z.2) j)^2} ≤
      (loss n p M)*
      (∑j:Fin p,affineLeaveTwoTail (dataWeightLaw P ν) n (fun z=>z.2*z.1 j) Prod.snd v) := by
  let Q:=dataWeightLaw P ν
  let e:=MeasurableEquiv.arrowProdEquivProdArrow (Vec p) ℝ (Fin n)
  have mp:MeasurePreserving e (sample Q n) ((sample P n).prod (sample ν n)):=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _:Fin n=>(P:Measure (Vec p))) (fun _:Fin n=>(ν:Measure ℝ))
  let E:=fun j:Fin p=>{z:Rows n p×Vec n|z.1∈irregular j ∧ v≤(column (transformed center z.1 z.2) j)^2}
  have one(j:Fin p): ((sample P n).prod (sample ν n)).real (E j)≤
      (loss n p M)*affineLeaveTwoTail Q n (fun z=>z.2*z.1 j) Prod.snd v:=by
    let X:=fun z:Vec p×ℝ=>z.1 j
    let A:=fun z:Vec p×ℝ=>z.2*z.1 j
    let C:=fun x:Fin n→Vec p×ℝ=>center (e x).1 j
    have xi:Integrable (fun z=>X z^4) (Q:Measure (Vec p×ℝ)):=by
      simpa only [mul_one,X,Q,dataWeightLaw] using (data.1 j).2.2.1.mul_prod (integrable_const (μ:=(ν:Measure ℝ)) (1:ℝ))
    have mom:(∫z,X z^4 ∂(Q:Measure (Vec p×ℝ)))≤M:=by
      change (∫z:Vec p×ℝ,z.1 j^4 ∂(P:Measure (Vec p)).prod (ν:Measure ℝ))≤M
      rw [integral_fun_fst (fun x:Vec p=>x j^4),measureReal_univ_eq_one,one_smul]
      exact (data.1 j).2.2.2
    have he:=affine_loss (n:=n) (p:=p) Q X A Prod.snd (by dsimp [X];fun_prop) (by dsimp [A];fun_prop)
      measurable_snd C (by exact (measurable_pi_apply j).comp (mc.comp (measurable_fst.comp e.measurable))) v xi mom
    have eq:e ⁻¹' E j = {x|((e x).1∈irregular j) ∧ v≤(partialSN univ (fun i=>A (x i)-C x*(x i).2))^2}:=by
      ext x;change (_∧ v≤(column (transformed center (e x).1 (e x).2) j)^2)↔_
      have id(i:Fin n):transformed center (e x).1 (e x).2 i j=A (x i)-C x*(x i).2:=by dsimp [transformed,e,A,C,X,MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow];ring
      simp only [column,partialSN,id,mem_setOf_eq,MeasurableEquiv.coe_mk]
    unfold Measure.real;rw [←mp.map_eq,MeasurableEquiv.map_apply,eq]
    exact he
  have sub:{z:Rows n p×Vec n|∃j:Fin p,z.1∈irregular j ∧ v≤(column (transformed center z.1 z.2) j)^2}⊆⋃j,E j:=
    fun _ ⟨j,h⟩=>mem_iUnion.mpr ⟨j,h⟩
  rw [mul_sum];exact ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le E)).trans (sum_le_sum fun j _=>one j)


theorem plane_loss {n p : ℕ} [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ) {M κ K B b : ℝ} (data : dataClass P M κ K) (weights : weightClass ν B)
    (bn : 0 ≤ b) (ru : rate n p ≤ 1) (hn : 4 ≤ n)
    (center : Rows n p → Fin p → ℝ) (mc : Measurable center) :
    let V := (1+M)*(1+B^4)
    let D := logSize n p
    ((sample P n).prod (sample ν n)).real {z | ∃ j : Fin p, z.1 ∈ irregular j ∧
      (lowerEnvelope p b)^2+2 ≤ (column (transformed center z.1 z.2) j)^2} ≤
      loss n p M*(planeEnvelopeConstant V b*D*sqrt D) := by
  intro V D
  let t := lowerEnvelope p b
  have tp := (envelope_mills_budget p bn).1
  have Mn : 0 ≤ M := (integral_nonneg (μ:=(P:Measure (Vec p)))
    (fun x => show 0 ≤ x (0:Fin p)^4 by positivity)).trans (data.1 0).2.2.2
  have vn : 0 ≤ V := by unfold V; positivity
  have cn : 0 ≤ loss n p M := by unfold loss; positivity
  let B':=max (planeTailPrice V (n-1) t) (planeTailPrice V (n-2) t)
  have bound(j:Fin p):affineLeaveTwoTail (dataWeightLaw P ν) n (fun z=>z.2*z.1 j) Prod.snd (t^2+2)≤B':=by
    apply Finset.sup'_le;intro I _
    split_ifs with h
    · rw [complement_plane_law]
      have small:I.card≤2:=by omega
      haveI:NeZero (n-I.card):=⟨by omega⟩
      have sub:{x:Rows (n-I.card) 2|t^2+2-(I.card:ℝ)≤fittedPlane x}⊆{x|t^2≤fittedPlane x}:=by
        intro x hx;have ct:(I.card:ℝ)≤2:=by exact_mod_cast small
        exact (show t^2≤t^2+2-(I.card:ℝ) from by linarith only [ct]).trans hx
      apply ((measureReal_mono sub).trans (fitted_plane_tail (weightPairLaw P ν j) (weightPair_data P ν j data weights) tp)).trans
      rcases h with h|h
      · rw [h];exact le_max_left ..
      · rw [h];exact le_max_right ..
    · exact (show 0 ≤ planeTailPrice V (n-1) t by unfold planeTailPrice;positivity).trans (le_max_left ..)

  apply (joint_loss (n:=n) P ν data (t^2+2) center mc).trans
  apply mul_le_mul_of_nonneg_left _ cn
  apply (sum_le_sum (s:=univ) fun j _ => bound j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold B'
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg p)]
  exact max_le (plane_envelope_sum vn bn hn (by omega) ru) (plane_envelope_sum vn bn hn (by omega) ru)

end OrdinaryWildThreeHalves.Move
end
end

/-! ## Design -/

section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.Move

variable {n p : ℕ} {M κ K B S b ρ : ℝ}

theorem design {P : ProbabilityMeasure (Vec p)}
    (h : SelfNormalized.WildCube.Data S M κ K b ρ n P) : dataClass P M κ K := by
  have second (j : Fin p) : (∫ x, (x j)^2 ∂(P : Measure (Vec p))) = 1 := by
    simp_rw [sq]; exact (h.std j).2
  have i2 (j : Fin p) : Integrable (fun x => (x j)^2) (P : Measure (Vec p)) := by
    by_contra bad
    have q := second j
    rw [integral_undef bad] at q
    norm_num at q
  have cross (i j : Fin p) : Integrable (fun x => x i*x j) (P : Measure (Vec p)) := by
    apply ((i2 i).add (i2 j)).mono' (show Measurable (fun x : Vec p => x i*x j)
      by fun_prop).aestronglyMeasurable
    filter_upwards with x
    change ‖x i*x j‖ ≤ (x i)^2+(x j)^2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x i + x j)],by nlinarith [sq_nonneg (x i-x j)]⟩
  constructor
  · intro j
    have power (z : ℝ) : |z|^(4:ℝ) = z^(4:ℕ) := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      exact Even.pow_abs (by decide) z
    exact ⟨(h.std j).1,second j,by simpa only [power] using h.fourth j⟩
  · intro z
    let f := fun i j (x : Vec p) => z i*(x i*x j)*z j
    have ij (i j : Fin p) : Integrable (f i j) (P : Measure (Vec p)) :=
      ((cross i j).const_mul _).mul_const _
    have e (x : Vec p) : (∑ j, z j*x j)^2 = ∑ i, ∑ j, f i j x := by
      rw [sq,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      ring
    have ie : (∫ x, (∑ j, z j*x j)^2 ∂(P : Measure (Vec p))) =
        ∑ i, ∑ j, z i * SelfNormalized.Specification.correl P i j * z j := by
      simp_rw [e]
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => ij i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum _ (fun j _ => ij i j)]
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      rw [integral_mul_const,integral_const_mul]
      rfl
    dsimp only
    rw [ie]
    exact h.spectrum z

theorem transfer_weight {ν : ProbabilityMeasure ℝ} (h : SelfNormalized.Specification.matching ν B) :
    weightClass ν B := ⟨h.2.2.1,h.2.2.2.1,h.2.1⟩

theorem any_loss [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (data : dataClass P M κ K) :
    (sample P n).real {x | ∃ j : Fin p, x ∈ irregular j} ≤ (p:ℝ)*loss n p M := by
  have per (j : Fin p) : (sample P n).real (irregular j) ≤ loss n p M := by
    have budget : complementBudget P n Set.univ 1 := by
      intro I _
      letI : IsProbabilityMeasure (Measure.pi (fun _ : {i : Fin n // i ∉ I} => (P : Measure (Vec p)))) := Measure.pi.instIsProbabilityMeasure _
      exact ⟨Set.univ,MeasurableSet.univ,fun _ _ => Set.mem_univ _,measureReal_le_one⟩
    have e := general_loss (p:=p) P (fun z => z j) (measurable_pi_apply _) _
      MeasurableSet.univ (data.1 j).2.2.1 (data.1 j).2.2.2 zero_le_one budget
    simpa only [Set.mem_univ,and_true,mul_one] using e
  have sub : {x : Rows n p | ∃ j : Fin p, x ∈ irregular j} ⊆ ⋃ j : Fin p, irregular j :=
    fun _ h => Set.mem_iUnion.mpr h
  apply ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le _)).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) fun j _ => per j

theorem center_tail [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p)) (data : dataClass P M κ K) :
    let D := logSize n p
    let q := sqrt D/sqrt n
    let d := M/(width n p)^3+4*q+sqrt n/n
    (sample P n).real {x | ∃ j : Fin p, x ∉ irregular j ∧ d < |(∑ i, x i j)/(n:ℝ)|} ≤
      2*p*exp (-3*D) := by
  intro D q d
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp : 0 < D := zero_lt_one.trans_le (logSize_ge_one n p)
  have wp : 0 < width n p := div_pos (sqrt_pos.mpr np) (sqrt_pos.mpr dp)
  have small : q * width n p ≤ 1 := by
    unfold q width D
    field_simp
  let top := sqrt (n:ℝ)
  have cc := simultaneous_retained_centers (n:=n) P (lo:=width n p) (h:=2) (L:=0) (a:=0) (hi:=top) (top:=top)
    data (sqrt_nonneg _) (by simp) wp (sqrt_nonneg _) (0:Fin p) small
  have law : ((sample P n).tilted (fun x => ∑ i, (0:ℝ)*cut top (x i (0:Fin p)))) = sample P n := by
    simp only [zero_mul,Finset.sum_const_zero]; exact tilted_zero _
  change ((sample P n).tilted (fun x => ∑ i, (0:ℝ)*cut top (x i (0:Fin p)))).real _ ≤ _ at cc
  rw [law] at cc
  apply le_trans _ cc
  apply measureReal_mono
  rintro x ⟨j,ret,bad⟩
  refine ⟨j,Or.inr ⟨ret,?_⟩⟩
  apply le_trans _ bad.le
  unfold d q D top
  simp
  linarith
  exact measure_ne_top _ _
end OrdinaryWildThreeHalves.Move
end
end

/-! ## Absolute Gaussian -/

section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.Move

open WildCountSupport.PopulationAssembly
open SelfNormalized.WildCube
variable {p : ℕ}

def upper (A : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) :=
  {g | ∀ j, correlatedObservation A g j ≤ s}

theorem upper_m (A : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) : MeasurableSet (upper A s) := by
  unfold upper
  rw [setOf_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le
    (show Measurable (fun g => correlatedObservation A g j) by unfold correlatedObservation; fun_prop)
    measurable_const

theorem flip (p : ℕ) :
    MeasurePreserving (fun g : Vec p => -g) (standardArray p) (standardArray p) := by
  have one : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨measurable_neg,?_⟩
    simpa using (gaussianReal_map_const_mul (μ := (0:ℝ)) (v := (1:ℝ≥0)) (-1))
  exact measurePreserving_pi _ _ (f:=fun _ x => -x) (fun _ => one)

theorem absolute_cdf (A : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) :
    curve A s = (standardArray p).real (upper A s ∩ (fun g => -g) ⁻¹' upper A s) := by
  have m := SelfNormalized.RowCoefficient.rectangleMeas
    (SelfNormalized.EmpiricalCube.cube_rectangle (p:=p) s)
  have a : Measurable A.mulVec := by unfold Matrix.mulVec dotProduct; fun_prop
  rw [curve_law,SelfNormalized.ProjectedSandwich.factorLaw,map_measureReal_apply a m]
  have eq : A.mulVec ⁻¹' SelfNormalized.EmpiricalCube.cube s =
      upper A s ∩ (fun g => -g) ⁻¹' upper A s := by
    ext g
    change (∀ j, |∑ l, A j l*g l| ≤ s) ↔ (∀ j, ∑ l, A j l*g l ≤ s) ∧
      (∀ j, ∑ l, A j l*(-g l) ≤ s)
    simp only [mul_neg,sum_neg_distrib,abs_le,neg_le,forall_and,and_comm]
  rw [eq]
  rfl

theorem central_abs (A : Matrix (Fin p) (Fin p) ℝ) {s η : ℝ} (ep : 0 < η)
    (central : curve A s ∈ Icc η (1-η)) :
    gaussianMaxCDF A s ∈ Icc (η/2) (1-η/2) := by
  let μ := standardArray p
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let U := upper A s
  let V := (fun g => -g) ⁻¹' U
  have e : μ.real V = μ.real U := congrArg ENNReal.toReal
    ((flip p).measure_preimage (upper_m A s).nullMeasurableSet)
  have mb : MeasurableSet V := (upper_m A s).preimage (flip p).measurable
  have f := measureReal_union_add_inter (μ:=μ) (s:=U) mb
  rw [absolute_cdf] at central
  change μ.real (U ∩ V) ∈ Icc η (1-η) at central
  change μ.real U ∈ Icc (η/2) (1-η/2)
  constructor
  · exact (half_le_self ep.le).trans (central.1.trans (measureReal_mono Set.inter_subset_left))
  · linarith only [f,e,central.2,measureReal_le_one (μ:=μ) (s:=U ∪ V)]

theorem absolute_increase (A : Matrix (Fin p) (Fin p) ℝ) {s t : ℝ} (le : s ≤ t) :
    curve A t - curve A s ≤ 2*(gaussianMaxCDF A t-gaussianMaxCDF A s) := by
  let μ := standardArray p
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let f := fun g : Vec p => -g
  let E := fun y => upper A y ∩ f ⁻¹' upper A y
  have us : upper A s ⊆ upper A t := fun _ h j => (h j).trans le
  have sub : E s ⊆ E t := Set.inter_subset_inter us (Set.preimage_mono us)
  have ms : MeasurableSet (E s) := (upper_m A s).inter ((upper_m A s).preimage (flip p).measurable)
  let B := upper A t \ upper A s
  have e : μ.real (f ⁻¹' B) = μ.real B := congrArg ENNReal.toReal
    ((flip p).measure_preimage ((upper_m A t).diff (upper_m A s)).nullMeasurableSet)
  have incl : E t \ E s ⊆ B ∪ f ⁻¹' B := by
    rintro x ⟨⟨u,v⟩,bad⟩
    by_cases h : x ∈ upper A s
    · exact Or.inr ⟨v,fun hv => bad ⟨h,hv⟩⟩
    · exact Or.inl ⟨u,h⟩
  rw [absolute_cdf,absolute_cdf]
  change μ.real (E t)-μ.real (E s) ≤ 2*(μ.real (upper A t)-μ.real (upper A s))
  rw [← measureReal_diff sub ms,← measureReal_diff us (upper_m A s)]
  exact ((measureReal_mono incl).trans (measureReal_union_le ..)).trans_eq
    (by change μ.real B + μ.real (f ⁻¹' B) = 2 * μ.real B; rw [e,two_mul])

theorem absolute_slope {n : ℕ} [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) {M κ K η s h t : ℝ} (data : dataClass P M κ K)
    (fac : ∀ i j, (∑ l, A i l*A j l) = WildCountSupport.Specification.correl P i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cent : curve A s ∈ Icc η (1-η))
    (hn : 0 ≤ h) (small : h*sqrt (logSize n p) ≤ 1) (near : |t-s| ≤ h) :
    |curve A t-curve A s| ≤ 2*localGaussianSlope K (η/2)*(h*sqrt (logSize n p)) := by
  have cmp := gaussian_local_cutoff_slope P A data fac kp (half_pos ep) (by linarith)
    (central_abs A ep cent) hn small near
  rcases le_total s t with st|st
  · rw [abs_of_nonneg (sub_nonneg.mpr (curve_mono A st))]
    linarith only [absolute_increase A st,(abs_le.mp cmp).2]
  · rw [abs_of_nonpos (sub_nonpos.mpr (curve_mono A st))]
    linarith only [absolute_increase A st,(abs_le.mp cmp).1]
end OrdinaryWildThreeHalves.Move
end
end

/-! ## Spikes -/

section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.Move

open SelfNormalized.WildCube
variable {n p : ℕ} [NeZero n] [NeZero p] {M κ K B η : ℝ}
def lossCap (M : ℝ) := M + M^2 + 2*M^2

theorem loss_budget (mp : 0 ≤ M) (ru : rate n p ≤ 1) :
    loss n p M*(logSize n p*sqrt (logSize n p)) ≤ lossCap M*(rate n p)^2 := by
  let D := logSize n p
  have d1 : 1 ≤ D := logSize_ge_one n p
  have dp := zero_lt_one.trans_le d1
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have sq3 : D^3 ≤ (n:ℝ) := by
    have r0 : 0 ≤ rate n p := by rw [rate_sqrt_form]; positivity
    have b := pow_le_pow_left₀ r0 ru 2
    rw [rate_squared,one_pow] at b
    exact (div_le_one np).mp b
  have d2 : D^2 ≤ (n:ℝ) := (pow_le_pow_right₀ d1 (by decide : 2 ≤ 3)).trans sq3
  have w2 : (width n p)^2 = (n:ℝ)/D := by
    rw [width,div_pow,sq_sqrt np.le,sq_sqrt dp.le]
  have w4 : (width n p)^4 = ((n:ℝ)/D)^2 := by rw [← w2]; ring
  have s4 : (sqrt n)^4 = (n:ℝ)^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt np.le]
  have le : loss n p M * D^2 ≤ lossCap M*(D^3/n) := by
    unfold loss lossCap
    dsimp only
    rw [w4,w2,s4]
    have prev : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have a1 : (n:ℝ)*(M/(n:ℝ)^2)*D^2 ≤ M*(D^3/n) := by
      calc
        _ = M*(D^2/n) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (pow_le_pow_right₀ d1 (by decide : 2 ≤ 3)) np.le) mp
    have a2 : ((n:ℝ)*(↑(n-1:ℕ))/2)*(M/((n:ℝ)/D)^2)^2*D^2 ≤ M^2*(D^3/n) := by
      calc
        _ = (M^2*(D^3/n))*((↑(n-1:ℕ)/(n:ℝ))*(D^3/n)/2) := by field_simp; ring
        _ ≤ _ := by
          apply mul_le_of_le_one_right (by positivity)
          have hh := mul_le_one₀ ((div_le_one np).mpr prev) (by positivity) ((div_le_one np).mpr sq3)
          linarith
    have a3 : 2*(M/((n:ℝ)/D))^2/2^2*D^2 ≤ 2*M^2*(D^3/n) := by
      have dn : D ≤ (n:ℝ) := (le_self_pow₀ d1 (by decide : (2:ℕ) ≠ 0)).trans d2
      calc
        _ = (2*M^2*(D^3/n))*(D/n/4) := by field_simp; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [(div_le_one np).mpr dn])
    linarith only [a1,a2,a3]
  rw [rate_squared]
  have pos : 0 ≤ loss n p M := by unfold loss; positivity
  exact (mul_le_mul_of_nonneg_left
    (show D*sqrt D ≤ D^2 by rw [sq]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_sqrt dp.le,sqrt_nonneg D]) dp.le)
    pos).trans le

def spikeCap (M K B η : ℝ) : ℝ :=
  lossCap M * (centralDimension K (η/2) +
    |planeEnvelopeConstant ((1+M)*(1+B^4)) (centralOffset K (η/2))|)

theorem spike_pos (mp : 0 ≤ M) (K B η : ℝ) : 0 ≤ spikeCap M K B η := by
  have h := centralDimension_one K (η/2)
  unfold spikeCap lossCap
  have c : 0 ≤ centralDimension K (η/2) := by linarith
  positivity

/-- With the wider deletion event the price is O(D³/n), including the
two-dimensional tail cost. This works for either choice of the center. -/
theorem spikes (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (data : dataClass P M κ K) (weights : weightClass ν B)
    (fac : ∀ i j, (∑ l, A i l*A j l) = WildCountSupport.Specification.correl P i j)
    (mp : 0 ≤ M) (kp : 0 < K) (ep : 0 < η) (hn : 4 ≤ n) (ru : rate n p ≤ 1)
    {s : ℝ} (central : curve A s ∈ Icc η (1-η))
    (center : Rows n p → Fin p → ℝ) (mc : Measurable center) :
    ((sample P n).prod (sample ν n)).real {z | ∃ j : Fin p, z.1 ∈ irregular j ∧
        s < |column (transformed center z.1 z.2) j|} ≤ spikeCap M K B η*(rate n p)^2 := by
  let V := (1+M)*(1+B^4)
  let b := centralOffset K (η/2)
  let C := centralDimension K (η/2)
  let E := planeEnvelopeConstant V b
  let D := logSize n p
  have c1 : 1 ≤ C := centralDimension_one _ _
  have d1 : 1 ≤ D := logSize_ge_one n p
  have d2 : 1 ≤ D*sqrt D := one_le_mul_of_one_le_of_one_le d1
    (by simpa using Real.sqrt_le_sqrt d1)
  have pos : 0 ≤ loss n p M := by unfold loss; positivity
  have le := loss_budget mp ru
  have cc : 0 ≤ C+|E| := by linarith [abs_nonneg E]
  change _ ≤ lossCap M * (C+|E|) * (rate n p)^2
  rw [mul_right_comm (lossCap M)]
  apply le_trans _ (mul_le_mul_of_nonneg_right le cc)
  by_cases big : C ≤ p
  · have lower := central_above_envelope P A data fac kp (half_pos ep) (central_abs A ep central).1 big
    apply le_trans _ (show loss n p M*(E*D*sqrt D) ≤ loss n p M*(D*sqrt D)*(C+|E|) by
      rw [mul_assoc E,mul_comm E,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self E]) (by positivity))
    apply le_trans _ (plane_loss P ν data weights (centralOffset_nonneg K (η/2)) ru hn center mc)
    apply measureReal_mono
    rintro z ⟨j,irr,gt⟩
    refine ⟨j,irr,?_⟩
    have y := pow_le_pow_left₀ (sqrt_nonneg _) (lower.trans gt.le) 2
    rw [sq_sqrt (by positivity),sq_abs] at y
    exact y
    exact measure_ne_top _ _
  · let bad := {x : Rows n p | ∃ j : Fin p, x ∈ irregular j}
    have sub : {z : Rows n p × Vec n | ∃ j : Fin p, z.1 ∈ irregular j ∧
        s < |column (transformed center z.1 z.2) j|} ⊆ bad ×ˢ Set.univ :=
      fun _ ⟨j,irr,_⟩ => ⟨⟨j,irr⟩,Set.mem_univ _⟩
    apply (measureReal_mono sub).trans
    rw [measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
    apply (any_loss P data).trans
    rw [mul_comm (p:ℝ)]
    exact mul_le_mul (le_mul_of_one_le_right pos d2)
      (by linarith [abs_nonneg E] : (p:ℝ) ≤ C+|E|) (Nat.cast_nonneg _) (by positivity)
end OrdinaryWildThreeHalves.Move
end
end

/-! ## Joint Tails -/

section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.Move

variable {n p : ℕ} [NeZero n] [NeZero p] {M κ K B : ℝ}
def scale (n p : ℕ) := sqrt (logSize n p) / sqrt n

theorem scale_sq (n p : ℕ) [NeZero n] [NeZero p] :
    scale n p ^2 = logSize n p / n := by
  rw [scale,div_pow,sq_sqrt (zero_le_one.trans (logSize_ge_one n p)),sq_sqrt (Nat.cast_nonneg _)]

theorem scale_le (n p : ℕ) [NeZero n] [NeZero p] :
    scale n p ≤ rate n p := by
  rw [rate_sqrt_form]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (sqrt_nonneg _) (logSize_ge_one n p))
    (sqrt_nonneg _)

theorem exp_cost (n p : ℕ) [NeZero n] [NeZero p] :
    2*(p:ℝ)*exp (-3*logSize n p) ≤ 2*(rate n p)^2 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d := logSize_ge_one n p
  have a : exp (-3*logSize n p) ≤ exp (-(log n + log p)) := by
    apply exp_le_exp.mpr
    unfold logSize at *
    linarith
  rw [exp_neg,exp_add,exp_log hn,exp_log hp] at a
  rw [rate_squared]
  calc
    _ ≤ 2*(p:ℝ)*((n:ℝ)*p)⁻¹ := mul_le_mul_of_nonneg_left a (by positivity)
    _ = 2*(1/(n:ℝ)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (one_le_pow₀ d) hn.le) (by norm_num)

def unusuallyLarge (n p : ℕ) : Set (Vec n) :=
  {w | 4*scale n p ≤ |(∑ i, w i)/(n:ℝ)|}

theorem weight_tail (ν : ProbabilityMeasure ℝ) (weights : weightClass ν B)
    (bp : 0 ≤ B) (small : scale n p * B ≤ 1) :
    (sample ν n).real (unusuallyLarge n p) ≤ 2*(rate n p)^2 := by
  let f := cut B
  have eq : f =ᵐ[(ν : Measure ℝ)] (fun w => w) := by
    filter_upwards [weights.2.2] with w hw
    simp [f,cut,hw]
  have me : |∫ x, f x ∂(ν : Measure ℝ)| ≤ 0 := by
    rw [integral_congr_ae eq,weights.1,abs_zero]
  have var : (∫ x, (f x)^2 ∂(ν : Measure ℝ)) ≤ 1 := by
    rw [integral_congr_ae (show (fun x => f x^2) =ᵐ[(ν : Measure ℝ)] (fun x => x^2)
      from eq.pow_const 2),weights.2.1]
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have sp : 0 < scale n p := div_pos (sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p)))
    (sqrt_pos.mpr np)
  have h := variance_sensitive_average ν (n:=n) (d:=4*scale n p) f (cut_measurable B)
    (abs_cut_cap bp) sp small me var
  have ev : unusuallyLarge n p =ᵐ[sample ν n] {x | 4*scale n p ≤ |blockAverage univ f x|} := by
    have g : ∀ᵐ w ∂sample ν n, ∀ i, f (w i) = w i := by
      apply ae_all_iff.mpr
      intro i
      exact Measure.pi_eval_preimage_null (fun _ : Fin n => (ν : Measure ℝ)) (i:=i)
        (s:={w | ¬ f w = w}) (ae_iff.mp eq)
    filter_upwards [g] with x hx
    change (4*scale n p ≤ |(∑ i, x i)/(n:ℝ)|) = (4*scale n p ≤ |(∑ i, f (x i))/(n:ℝ)|)
    simp only [hx]
  have e : (n:ℝ)*(scale n p*0 + (scale n p)^2*1 - scale n p*(4*scale n p)) =
      -3*logSize n p := by
    have t := (eq_div_iff np.ne').mp (scale_sq n p)
    linarith only [t]
  rw [e] at h
  rw [measureReal_congr ev]
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  exact h.trans ((mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ 2*p)
    (exp_pos _).le).trans (exp_cost n p))

def denomSize (M B : ℝ) := 256*(4*(1+(1+M)*(1+B^4)))^2

def short (n p : ℕ) : Set (Rows n p × Vec n) :=
  {z | ∃ j : Fin p, (∑ i, (z.2 i*z.1 i j)^2) < (n:ℝ)/4}

theorem denom_tail (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (data : dataClass P M κ K) (weights : weightClass ν B) (mp : 0 ≤ M)
    (small : 3*logSize n p*denomSize M B ≤ n) :
    ((sample P n).prod (sample ν n)).real (short n p) ≤ 2*(rate n p)^2 := by
  let Q := dataWeightLaw P ν
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Vec p) ℝ (Fin n)
  have law : MeasurePreserving e (sample Q n) ((sample P n).prod (sample ν n)) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _:Fin n => (P:Measure (Vec p)))
      (fun _:Fin n => (ν:Measure ℝ))
  let S := fun j : Fin p => {z : Rows n p × Vec n | (∑ i, (z.2 i*z.1 i j)^2) < (n:ℝ)/4}
  have per (j : Fin p) : ((sample P n).prod (sample ν n)).real (S j) ≤ 2*exp (-3*logSize n p) := by
    let R := weightPairLaw P ν j
    have mpair : MeasurePreserving (fun x : Fin n → Vec p × ℝ => fun i => weightPair j (x i))
        (sample Q n) (sample R n) := by
      apply measurePreserving_pi
      intro i
      exact ⟨weightPair_meas j,rfl⟩
    have row := (weightPair_data P ν j data weights).1 0
    have si : Integrable (fun x => x 0 ^ 2) (R : Measure (Vec 2)) := by
      by_contra bad
      have v := row.2.1
      change (∫ x, x 0 ^ 2 ∂(R : Measure (Vec 2))) = 1 at v
      rw [integral_undef bad] at v
      norm_num at v
    have t := square_sum_lower_tail R n (fun x => x 0) (measurable_pi_apply 0)
      row.2.2.1 si row.2.1 row.2.2.2
    have mb : MeasurableSet {x : Rows n 2 | (∑ i, (x i 0)^2) < (n:ℝ)/4} :=
      measurableSet_lt (by fun_prop) measurable_const
    have em : MeasurableSet (S j) := measurableSet_lt (by fun_prop) measurable_const
    have dpos : 0 < denomSize M B := by unfold denomSize; positivity
    have ex : -(n:ℝ)/denomSize M B ≤ -3*logSize n p := by
      rw [div_le_iff₀ dpos]
      linarith only [small]
    apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ex) (by norm_num : (0:ℝ) ≤ 2))
    apply le_trans _ t
    exact le_of_eq ((congrArg ENNReal.toReal (law.measure_preimage em.nullMeasurableSet)).symm.trans
      (congrArg ENNReal.toReal (mpair.measure_preimage mb.nullMeasurableSet)))
  have sub : short n p ⊆ ⋃ j, S j := fun _ h => Set.mem_iUnion.mpr h
  apply ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le S)).trans
  apply (sum_le_sum (s:=univ) fun j _ => per j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_trans (le_of_eq (by ring)) (exp_cost n p)
end OrdinaryWildThreeHalves.Move
end
end

/-! ## Shift -/

section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.Move

variable {n p : ℕ} {M B η : ℝ}

def length (x : Vec n) := sqrt (∑ i, (x i)^2)

theorem length_equiv (x : Vec n) :
    length x = ‖((SelfNormalized.PositiveScalar.coeffs n).symm x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs,length]
  rfl

theorem length_change (x w : Vec n) (b : ℝ) :
    |length (fun i => x i - b*w i) - length x| ≤ |b| * length w := by
  let X : EuclideanSpace ℝ (Fin n) := (SelfNormalized.PositiveScalar.coeffs n).symm x
  let W : EuclideanSpace ℝ (Fin n) := (SelfNormalized.PositiveScalar.coeffs n).symm w
  simp only [length_equiv]
  change |‖X - b • W‖-‖X‖| ≤ |b| * ‖W‖
  apply (abs_norm_sub_norm_le _ _).trans
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs]

theorem score_fact (x : Vec n) : |partialSN univ x| * length x = |∑ i, x i| := by
  have pos : 0 ≤ length x := sqrt_nonneg _
  rw [← abs_of_nonneg pos,← abs_mul]
  have id : partialSN univ x * length x = ∑ i, x i := by
    by_cases h : length x = 0
    · have e : (∑ i, (x i)^2) = 0 := by
        rw [← sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))]
        change (length x)^2 = 0
        rw [h]; norm_num
      have each (i : Fin n) : x i = 0 := by
        have j := single_le_sum (s:=univ) (f:=fun i => (x i)^2)
          (fun j _ => sq_nonneg (x j)) (mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm (j.trans_eq e) (sq_nonneg _))
      rw [h,mul_zero]; simp [each]
    · exact div_mul_cancel₀ _ h
  rw [id]

/-- Both sides are divided by the original weighted norm for the comparison.
A zero norm on the recentered side is covered by the zero convention. -/
theorem compare (x w : Vec n) {b s u : ℝ} (sp : 0 ≤ s) (xp : 0 < length x)
    (window : |b| * (|∑ i, w i| + s*length w) ≤ u*length x) :
    let y := fun i => x i - b*w i
    (|partialSN univ x| ≤ s-u → |partialSN univ y| ≤ s) ∧
    (|partialSN univ y| ≤ s → |partialSN univ x| ≤ s+u) := by
  intro y
  have e : |(∑ i, y i)-(∑ i, x i)| = |b| * |∑ i, w i| := by
    simp only [y,sum_sub_distrib,← Finset.mul_sum,sub_right_comm _ _ (∑ i, x i),
      sub_self,zero_sub,abs_neg,abs_mul]
  have d : |(|∑ i, y i| - |∑ i, x i|)| ≤ |b| * |∑ i, w i| := (abs_abs_sub_abs_le ..).trans_eq e
  have q : |length y-length x| ≤ |b| * length w := length_change x w b
  have yp : 0 ≤ length y := sqrt_nonneg _
  constructor
  · intro raw
    rcases eq_or_lt_of_le yp with z|yp
    · change |(∑ i, y i)/length y| ≤ s
      rw [← z,div_zero,abs_zero]
      exact sp
    apply le_of_mul_le_mul_right _ yp
    rw [score_fact]
    have h := mul_le_mul_of_nonneg_right raw xp.le
    rw [score_fact] at h
    linarith only [h,window,(abs_le.mp d).2,mul_le_mul_of_nonneg_left (abs_le.mp q).1 sp]
  · intro cen
    apply le_of_mul_le_mul_right _ xp
    rw [score_fact]
    have h := mul_le_mul_of_nonneg_right cen yp
    rw [score_fact] at h
    linarith only [h,window,(abs_le.mp d).1,mul_le_mul_of_nonneg_left (abs_le.mp q).2 sp]

def windowFactor (M B η : ℝ) : ℝ :=
  2*(M+5)*(4+gaussianSaddleCap (η/2)*B)

def windowSize (n p : ℕ) (M B η : ℝ) : ℝ :=
  windowFactor M B η*logSize n p/sqrt n

theorem window_pos (mp : 0 ≤ M) (bp : 0 ≤ B) (η : ℝ) :
    0 < windowFactor M B η := by unfold windowFactor gaussianSaddleCap; positivity

theorem window_eq [NeZero n] [NeZero p] :
    windowSize n p M B η * sqrt (logSize n p) = windowFactor M B η*rate n p := by
  rw [windowSize,rate_sqrt_form]
  ring

def meanCap (n p : ℕ) (M : ℝ) := M/(width n p)^3+4*scale n p+sqrt n/n

theorem mean_le [NeZero n] [NeZero p] (mp : 0 ≤ M) (ru : rate n p ≤ 1) :
    meanCap n p M ≤ (M+5)*scale n p := by
  have q := (scale_le n p).trans ru
  have q0 : 0 ≤ scale n p := by unfold scale; positivity
  have sc : M/(width n p)^3 = M*(scale n p)^3 := by
    rw [div_eq_mul_inv,← inv_pow,width,inv_div,scale]
  have q3 : (scale n p)^3 ≤ scale n p := by
    simpa using pow_le_pow_of_le_one q0 q (by decide : 1 ≤ (3:ℕ))
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ds : 1 ≤ sqrt (logSize n p) := by simpa using Real.sqrt_le_sqrt (logSize_ge_one n p)
  have e : sqrt n / (n:ℝ) ≤ scale n p := by
    unfold scale
    rw [div_le_div_iff₀ np (sqrt_pos.mpr np),← sq,sq_sqrt np.le]
    exact le_mul_of_one_le_left np.le ds
  unfold meanCap
  rw [sc]
  linarith only [e,mul_le_mul_of_nonneg_left q3 mp]

theorem valid_window [NeZero n] [NeZero p] (mp : 0 ≤ M) (bp : 0 ≤ B)
    (ru : rate n p ≤ 1) {s b : ℝ} (sp : 0 ≤ s)
    (st : s ≤ gaussianSaddleCap (η/2)*sqrt (logSize n p))
    (x w : Vec n) (den : (n:ℝ)/4 ≤ ∑ i, (x i)^2)
    (cap : ∀ i, |w i| ≤ B) (avg : |(∑ i, w i)/(n:ℝ)| ≤ 4*scale n p)
    (bm : |b| ≤ meanCap n p M) :
    |b| * (|∑ i, w i| + s*length w) ≤ windowSize n p M B η * length x := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dn := zero_le_one.trans (logSize_ge_one n p)
  have wi : length w ≤ B*sqrt n := by
    unfold length
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt np.le]
    have eq (i : Fin n) : (w i)^2 ≤ B^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cap i) 2
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s:=univ) fun i _ => eq i)
  have low : sqrt n/2 ≤ length x := by
    have u := sqrt_le_sqrt den
    rwa [Real.sqrt_div np.le,show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]] at u
  rw [abs_div,abs_of_pos np,div_le_iff₀ np] at avg
  have h := add_le_add avg (mul_le_mul st wi (sqrt_nonneg _) (by unfold gaussianSaddleCap; positivity))
  have wp : 0 ≤ windowSize n p M B η := by
    unfold windowSize
    exact div_nonneg (mul_nonneg (window_pos mp bp η).le dn) (sqrt_nonneg _)
  apply (mul_le_mul (bm.trans (mean_le mp ru)) h
    (add_nonneg (abs_nonneg _) (mul_nonneg sp (sqrt_nonneg _))) (by unfold scale; positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left low wp)
  apply le_of_eq
  unfold scale windowSize windowFactor
  have ns := sqrt_pos.mpr np
  field_simp
  ring_nf
  simp only [sq_sqrt np.le,sq_sqrt dn]
  ring
end OrdinaryWildThreeHalves.Move
end
end

/-! ## Compare -/

section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.Move

open SelfNormalized.WildCube
variable {n p : ℕ} [NeZero n] [NeZero p] {M κ K B η s : ℝ}

def center (x : Rows n p) (j : Fin p) := (∑ i, x i j)/(n:ℝ)
def scoreOK (x : Rows n p) (t : ℝ) := ∀ j, |column x j| ≤ t
def base (x : Rows n p) (w : Vec n) : Rows n p := fun i j => w i*x i j
def regularMean (n p : ℕ) (M : ℝ) : Set (Rows n p) :=
  {x | ∃ j, x ∉ irregular j ∧ meanCap n p M < |center x j|}
def spikeEvent (c : Rows n p → Fin p → ℝ) (s : ℝ) : Set (Rows n p × Vec n) :=
  {z | ∃ j : Fin p, z.1 ∈ irregular j ∧ s < |column (transformed c z.1 z.2) j|}
def miss (s u : ℝ) : Set (Rows n p × Vec n) :=
  {z | (scoreOK (base z.1 z.2) (s-u) ∧ ¬scoreOK (resample z.1 z.2) s) ∨
       (scoreOK (resample z.1 z.2) s ∧ ¬scoreOK (base z.1 z.2) (s+u))}

omit [NeZero n] [NeZero p] in
theorem miss_meas (s u : ℝ) : MeasurableSet (miss (n:=n) (p:=p) s u) := by
  have raw (t : ℝ) : MeasurableSet {z : Rows n p × Vec n | scoreOK (base z.1 z.2) t} := by
    unfold scoreOK
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le
      (by unfold column base; fun_prop) measurable_const
  have cen : MeasurableSet {z : Rows n p × Vec n | scoreOK (resample z.1 z.2) s} := by
    unfold scoreOK
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le
      (by unfold column resample; fun_prop) measurable_const
  exact ((raw (s-u)).inter cen.compl).union (cen.inter (raw (s+u)).compl)

def violation (n : ℕ) (B : ℝ) : Set (Vec n) := {w | ¬ ∀ i, |w i| ≤ B}

omit [NeZero n] in
theorem support_null (ν : ProbabilityMeasure ℝ) (weights : weightClass ν B) (n : ℕ) :
    (sample ν n).real (violation n B) = 0 := by
  have h : ∀ᵐ w ∂sample ν n, ∀ i, |w i| ≤ B := by
    apply ae_all_iff.mpr
    intro i
    exact Measure.pi_eval_preimage_null (fun _ : Fin n => (ν : Measure ℝ)) (i:=i)
      (s:={w | ¬ |w| ≤ B}) (ae_iff.mp weights.2.2)
  exact congrArg ENNReal.toReal (ae_iff.mp h)

theorem miss_subset (mp : 0 ≤ M) (bp : 0 ≤ B) (ru : rate n p ≤ 1)
    (sp : 0 ≤ s) (st : s ≤ gaussianSaddleCap (η/2)*sqrt (logSize n p)) :
    miss (n:=n) (p:=p) s (windowSize n p M B η) ⊆
      (regularMean n p M ×ˢ Set.univ) ∪ (Set.univ ×ˢ unusuallyLarge n p) ∪
      (Set.univ ×ˢ violation n B) ∪ short n p ∪ spikeEvent center s ∪
      spikeEvent (fun _ _ => 0) s := by
  rintro ⟨x,w⟩ h
  by_contra bad
  simp only [Set.mem_union,Set.mem_prod,Set.mem_univ,and_true,true_and,not_or] at bad
  rcases bad with ⟨⟨⟨⟨⟨badm,badw⟩,badh⟩,badd⟩,badc⟩,badr⟩
  have cap : ∀ i, |w i| ≤ B := not_not.mp badh
  have avg : |(∑ i, w i)/(n:ℝ)| ≤ 4*scale n p := (lt_of_not_ge badw).le
  have raw : transformed (fun _ _ => 0) x w = base x w := by ext; simp [transformed,base]
  let u := windowSize n p M B η
  have un : 0 ≤ u := div_nonneg (mul_nonneg (window_pos mp bp η).le
    (zero_le_one.trans (logSize_ge_one n p))) (sqrt_nonneg _)
  have good (j : Fin p) (reg : x ∉ irregular j) :
      (|column (base x w) j| ≤ s-u → |column (resample x w) j| ≤ s) ∧
      (|column (resample x w) j| ≤ s → |column (base x w) j| ≤ s+u) := by
    let y := fun i => w i*x i j
    have den : (n:ℝ)/4 ≤ ∑ i, (y i)^2 := le_of_not_gt (fun h => badd ⟨j,h⟩)
    have bm : |center x j| ≤ meanCap n p M := le_of_not_gt (fun h => badm ⟨j,reg,h⟩)
    have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    have yp : 0 < length y := sqrt_pos.mpr (lt_of_lt_of_le (by positivity) den)
    have e : (fun i => y i - center x j*w i) = fun i => resample x w i j := by
      ext i
      unfold y center resample
      ring
    have hh := compare y w sp yp (valid_window mp bp ru sp st y w den cap avg bm)
    dsimp only at hh
    rw [e] at hh
    exact hh
  rcases h with ⟨lo,fail⟩|⟨hi,fail⟩
  · apply fail
    intro j
    by_cases reg : x ∈ irregular j
    · exact le_of_not_gt fun gt => badc ⟨j,reg,gt⟩
    · exact (good j reg).1 (lo j)
  · apply fail
    intro j
    by_cases reg : x ∈ irregular j
    · have e : |column (transformed (fun _ _ => 0) x w) j| ≤ s :=
        le_of_not_gt fun gt => badr ⟨j,reg,gt⟩
      rw [raw] at e
      exact e.trans (le_add_of_nonneg_right un)
    · exact (good j reg).2 (hi j)

def jointCap (M K B η : ℝ) := 6+2*spikeCap M K B η

theorem joint_bound (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (data : dataClass P M κ K) (weights : weightClass ν B)
    (fac : ∀ i j, (∑ l, A i l*A j l) = WildCountSupport.Specification.correl P i j)
    (mp : 0 ≤ M) (bp : 0 ≤ B) (kp : 0 < K) (ep : 0 < η) (eu : η < 1)
    (hn : 4 ≤ n) (ru : rate n p ≤ 1) (sm : scale n p * B ≤ 1)
    (dm : 3*logSize n p*denomSize M B ≤ n) (central : curve A s ∈ Icc η (1-η)) :
    ((sample P n).prod (sample ν n)).real (miss (n:=n) (p:=p) s (windowSize n p M B η)) ≤
      jointCap M K B η * (rate n p)^2 := by
  let μ := sample P n
  let W := sample ν n
  let Q := μ.prod W
  have sn : 0 ≤ s := by
    by_contra! neg
    have none : SelfNormalized.EmpiricalCube.cube (p:=p) s = ∅ := by
      ext x
      exact iff_of_false (fun h => (not_le.mpr neg) ((abs_nonneg _).trans (h (0:Fin p)))) id
    rw [curve_law,none,measureReal_empty] at central
    exact (not_le.mpr ep) central.1
  have st := (le_max_left s 0).trans (gaussian_moving_saddle_cap (n:=n) P A data fac
    (half_pos ep) (by linarith) (central_abs A ep central).2)
  have bc := spikes P ν A data weights fac mp kp ep hn ru central (center (n:=n)) (by unfold center; fun_prop)
  have br := spikes P ν A data weights fac mp kp ep hn ru central (fun _ _ => 0) measurable_const
  have c : μ.real (regularMean n p M) ≤ 2*(rate n p)^2 :=
    (center_tail (n:=n) P data).trans (exp_cost n p)
  have w := weight_tail ν weights bp sm
  have no := support_null ν weights n
  have dd := denom_tail P ν data weights mp dm
  have cx : Q.real (regularMean n p M ×ˢ Set.univ) ≤ 2*(rate n p)^2 := by
    rw [show Q = μ.prod W from rfl,measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
    exact c
  have wx : Q.real (Set.univ ×ˢ unusuallyLarge n p) ≤ 2*(rate n p)^2 := by
    rw [show Q = μ.prod W from rfl,measureReal_prod_prod,measureReal_univ_eq_one,one_mul]
    exact w
  have nx : Q.real (Set.univ ×ˢ violation n B) ≤ 0 := by
    rw [show Q = μ.prod W from rfl,measureReal_prod_prod,measureReal_univ_eq_one,one_mul]
    exact no.le
  apply (measureReal_mono (μ:=Q) (miss_subset mp bp ru sn st)).trans
  have glue {U V : Set (Rows n p × Vec n)} {c d : ℝ} (l : Q.real U ≤ c) (r : Q.real V ≤ d) :
      Q.real (U ∪ V) ≤ c+d := (measureReal_union_le _ _).trans (add_le_add l r)
  exact (glue (glue (glue (glue (glue cx wx) nx) dd) bc) br).trans_eq
    (by unfold jointCap; ring)
end OrdinaryWildThreeHalves.Move
end
end

/-! ## Actual -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

open OrdinaryWildThreeHalves.Move
variable [NeZero p]

def outside (ν : ProbabilityMeasure ℝ) (s u : ℝ) (x : Rows n p) :=
  (Gaussian.weights ν n).real (Prod.mk x ⁻¹' miss s u)

theorem bracket_raw (ν : ProbabilityMeasure ℝ) (s u : ℝ) (x : Rows n p) :
    wildCDF ν s x ≤ rawCDF ν (s+u) x + outside ν s u x ∧
    rawCDF ν (s-u) x ≤ wildCDF ν s x + outside ν s u x := by
  let W := Gaussian.weights ν n
  let E := {w : Vec n | scoreOK (OrdinaryWildThreeHalves.resample x w) s}
  let R := fun t => {w : Vec n | scoreOK (base x w) t}
  let D := Prod.mk x ⁻¹' miss s u
  have e : wildCDF ν s x = W.real E := by
    change W.real {w | maximum .absolute (weighted (centered x) w) ≤ s} = _
    congr 1
    ext w
    simp only [mem_setOf_eq,maximum_le_iff,coordScore,E,scoreOK]
    rfl
  rw [e]
  change W.real E ≤ W.real (R (s+u)) + W.real D ∧
    W.real (R (s-u)) ≤ W.real E + W.real D
  constructor
  · apply le_trans _ (measureReal_union_le _ _)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw
    exact or_iff_not_imp_left.mpr (fun h => Or.inr ⟨hw,h⟩)
  · apply le_trans _ (measureReal_union_le _ _)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw
    exact or_iff_not_imp_left.mpr (fun h => Or.inl ⟨hw,h⟩)

omit [NeZero p] in
theorem raw_sq_int (P : RowLaw p) (ν : ProbabilityMeasure ℝ) (t a : ℝ) (n : ℕ) :
    Integrable (fun x => (rawCDF ν t x-a)^2) (sample P n) := by
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  have i : Integrable (rawCDF ν t) (sample P n) := rawProb_int P ν n (cube_test p t)
  apply (integrable_const (μ:=sample P n) ((1+|a|)^2)).mono'
    ((i.aemeasurable.sub_const a).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  have l : 0 ≤ rawCDF ν t x := measureReal_nonneg
  have r : rawCDF ν t x ≤ 1 := measureReal_le_one
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add ((abs_of_nonneg l).trans_le r) le_rfl)) _

theorem bracket_sq {x y z a b c d e : ℝ}
    (l : x ≤ y+e) (r : z ≤ x+e) (h : |b-a| ≤ d) (k : |c-a| ≤ d)
    (e0 : 0 ≤ e) (e1 : e ≤ 1) :
    (x-a)^2 ≤ 3*((y-b)^2+(z-c)^2+d^2+e) := by
  have small : e^2 ≤ e := by nlinarith
  have tri (t : ℝ) : (t+d+e)^2 ≤ 3*(t^2+d^2+e) := by
    nlinarith only [small,sq_nonneg (t-d),sq_nonneg (d-e),sq_nonneg (t-e)]
  rcases le_total a x with h0|h0
  · have up : x-a ≤ (y-b)+d+e := by linarith [(abs_le.mp h).2]
    apply (pow_le_pow_left₀ (sub_nonneg.mpr h0) up 2).trans
    nlinarith only [tri (y-b),sq_nonneg (z-c)]
  · have up : a-x ≤ (c-z)+d+e := by linarith [(abs_le.mp k).1]
    rw [show (x-a)^2 = (a-x)^2 by ring]
    apply (pow_le_pow_left₀ (sub_nonneg.mpr h0) up 2).trans
    nlinarith only [tri (c-z),sq_nonneg (y-b)]

end SelfNormalized.WildCube.Replica
end
end

/-! ## Integrated -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

open OrdinaryWildThreeHalves.Move
variable [NeZero p]

theorem mse_transfer (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (ν : ProbabilityMeasure ℝ) (s u d r k : ℝ)
    (raw : ∀ t : ℝ, (∫ x, (rawCDF ν t x-curve A t)^2 ∂sample P n) ≤ 3*r)
    (slope : ∀ t : ℝ, |t-s| ≤ u → |curve A t-curve A s| ≤ d)
    (up : 0 ≤ u)
    (bad : ((sample P n).prod (Gaussian.weights ν n)).real (miss (n:=n) (p:=p) s u) ≤ k) :
    (∫ x, errSq ν s (curve A s) x ∂sample P n) ≤ 18*r+3*(d^2+k) := by
  let μ := sample P n
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  obtain ⟨o,oe⟩ := Gaussian.slice μ (Gaussian.weights ν n) _ (miss_meas (p:=p) s u)
  have oi : Integrable (outside ν s u) μ := o
  have om : (∫ x, outside ν s u x ∂μ) ≤ k := oe.ge.trans bad
  let f := fun (t : ℝ) (x : Rows n p) => (rawCDF ν t x - curve A t)^2
  have i (t : ℝ) : Integrable (f t) μ := raw_sq_int P ν t _ _
  have ii : Integrable (fun x => f (s+u) x + f (s-u) x) μ := (i (s+u)).add (i (s-u))
  have iii : Integrable (fun x => f (s+u) x + f (s-u) x + d^2) μ := ii.add (integrable_const (d^2))
  have pt (x : Rows n p) : errSq ν s (curve A s) x ≤
      3*(f (s+u) x + f (s-u) x + d^2 + outside ν s u x) := by
    have br := bracket_raw ν s u x
    exact bracket_sq br.1 br.2 (slope _ (by simp [abs_of_nonneg up]))
      (slope _ (by rw [show s-u-s = -u by ring,abs_neg,abs_of_nonneg up]))
      measureReal_nonneg measureReal_le_one
  have q := integral_mono (errSq_integrable μ ν s (curve A s))
    ((iii.add oi).const_mul 3) pt
  apply q.trans
  change (∫ x, 3*(f (s+u) x + f (s-u) x + d^2 + outside ν s u x) ∂μ) ≤ _
  rw [integral_const_mul,integral_add iii oi,integral_add ii (integrable_const _),
    integral_add (i (s+u)) (i (s-u)),integral_const,measureReal_univ_eq_one,one_smul]
  have a : (∫ x, f (s+u) x ∂μ) ≤ 3*r := raw _
  have b' : (∫ x, f (s-u) x ∂μ) ≤ 3*r := raw _
  linarith only [a,b',om]

end SelfNormalized.WildCube.Replica
end
end

/-! ## Scale -/

section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.Move

variable {n p : ℕ} [NeZero n] [NeZero p] {M B η : ℝ}

def limitFactor (M B η : ℝ) :=
  4+3*denomSize M B+B^2+(windowFactor M B η)^2

theorem threshold (small : limitFactor M B η * (rate n p)^2 < 1) (bp : 0 ≤ B) :
    4 ≤ n ∧ rate n p ≤ 1 ∧ scale n p*B ≤ 1 ∧
    3*logSize n p*denomSize M B ≤ n ∧ windowFactor M B η*rate n p ≤ 1 := by
  let D := logSize n p
  let H := limitFactor M B η
  have d1 : 1 ≤ D := logSize_ge_one n p
  have d3 : D ≤ D^3 := by
    simpa using pow_le_pow_right₀ d1 (show 1 ≤ 3 by decide)
  have dn : 0 ≤ denomSize M B := by unfold denomSize; positivity
  have big : 4 ≤ H := by unfold H limitFactor; linarith [sq_nonneg B,sq_nonneg (windowFactor M B η)]
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have bd : H * D^3 < (n:ℝ) := by
    rw [rate_squared,←mul_div_assoc,div_lt_iff₀ np,one_mul] at small
    exact small
  have hn : H ≤ (n:ℝ) := le_trans (le_mul_of_one_le_right (by linarith) (d1.trans d3)) bd.le
  have useSq (t : ℝ) (ht : t^2 ≤ H) : t * rate n p ≤ 1 := by
    have h : (t * rate n p)^2 ≤ 1 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans small.le
    nlinarith
  refine ⟨by exact_mod_cast big.trans hn,by simpa using useSq 1 (by linarith),?_,?_,?_⟩
  · rw [mul_comm]
    apply (mul_le_mul_of_nonneg_left (scale_le n p) bp).trans
    apply useSq
    unfold H limitFactor
    linarith [sq_nonneg (windowFactor M B η)]
  · have hh : 3*denomSize M B ≤ H := by
      unfold H limitFactor
      linarith [sq_nonneg B,sq_nonneg (windowFactor M B η)]
    rw [mul_right_comm]
    exact (mul_le_mul hh d3 (zero_le_one.trans d1) (by linarith)).trans bd.le
  · apply useSq
    unfold H limitFactor
    linarith [sq_nonneg B]

end OrdinaryWildThreeHalves.Move
end
end

/-! ## Budget -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (logSize rate rate_squared logSize_ge_one)
variable [NeZero n] [NeZero p]

theorem budget (n p : ℕ) [NeZero n] [NeZero p] :
    (rate n p)^2 ≤ 4*relaxed n p := by
  let L := ell p
  let Q := 1+log n
  have lp : 1 ≤ L := le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos p))
  have qp : 1 ≤ Q := le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos n))
  have d : logSize n p ≤ L+Q := by unfold L Q ell logSize; linarith
  have cmp : (logSize n p)^3 ≤ (L+Q)^3 :=
    pow_le_pow_left₀ (zero_le_one.trans (logSize_ge_one n p)) d 3
  have l2 : 1 ≤ L^2 := one_le_pow₀ lp
  have q5 : Q^3 ≤ L^2*Q^5 := (pow_le_pow_right₀ qp (show 3 ≤ 5 by decide)).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans qp) 5) l2)
  rw [rate_squared,relaxed,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change _ ≤ 4*(L^3+L^2*Q^5)
  linarith only [cmp,q5,mul_nonneg (sq_nonneg (L-Q)) (show 0 ≤ L+Q by linarith)]

theorem relaxed_pos (n p : ℕ) [NeZero n] [NeZero p] : 0 < relaxed n p := by
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h := budget n p
  rw [rate_squared] at h
  linarith only [h,div_pos (pow_pos dp 3) np]

omit [NeZero n] in
theorem unit_bound (P : RowLaw p) (ν : ProbabilityMeasure ℝ) (s a : ℝ) (n : ℕ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    (∫ x, errSq ν s a x ∂sample P n) ≤ 1 := by
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  have pt (x : Rows n p) : errSq ν s a x ≤ 1 := by
    obtain ⟨l,r⟩ := wildCDF_mem ν s x
    unfold errSq
    nlinarith only [mul_nonneg (show 0 ≤ 1-(wildCDF ν s x-a) by linarith)
      (show 0 ≤ 1+(wildCDF ν s x-a) by linarith)]
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono (errSq_integrable (sample P n) ν s a) (integrable_const _) pt

end SelfNormalized.WildCube.Replica
end
end

/-! ## Centered -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (logSize rate localGaussianSlope logSize_ge_one)

/-- At every deterministic central radius, the actual *centered* single wild
CDF has unconditional mean-square error at most C R. No extra empirical law
assumptions, no additional moment, and no restriction coupling p and n. -/
theorem actual_mse (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → ∀ s : ℝ,
      curve A s ∈ Icc (η/2) (1-η/2) →
      (∫ x, errSq ν s (curve A s) x ∂sample P n) ≤ C * relaxed n p := by
  obtain ⟨C,S,cp,sp,raw⟩ := before_centering h
  let e := η/2
  let H := limitFactor M B e
  let J := jointCap M K B e
  let W := windowFactor M B e
  let L := 2*localGaussianSlope K (e/2)*W
  have ep : 0 < e := half_pos h.eta_pos
  have eu : e < 1 := by unfold e; linarith [h.eta_lt]
  have kp := h.lower.trans_le h.ordered
  have wt := transfer_weight h.weights
  obtain ⟨z,wz⟩ := wt.2.2.exists
  have bp : 0 ≤ B := (abs_nonneg _).trans wz
  have hp : 0 ≤ H := by unfold H limitFactor denomSize; positivity
  have jp : 0 ≤ J := by unfold J jointCap; linarith [spike_pos h.moment K B e]
  refine ⟨18*C+12*(L^2+J)+4*H,S,by positivity,sp,?_⟩
  intro n p _ _ P A data fac s cent
  have r := (relaxed_pos n p).le
  have bgt := budget n p
  by_cases small : H * (rate n p)^2 < 1
  · obtain ⟨hn,ru,sm,dm,su⟩ := threshold small bp
    have bad := joint_bound P ν A (design data) wt fac h.moment bp kp ep eu hn ru sm dm cent
    let u := windowSize n p M B e
    have un : 0 ≤ u := div_nonneg (mul_nonneg (window_pos h.moment bp e).le
      (zero_le_one.trans (logSize_ge_one n p))) (sqrt_nonneg _)
    have c : u*sqrt (logSize n p) = W*rate n p := window_eq
    have slope (t : ℝ) (near : |t-s| ≤ u) : |curve A t-curve A s| ≤ L*rate n p := by
      have q := absolute_slope P A (design data) fac kp ep eu cent un (c.trans_le su) near
      rw [c,←mul_assoc] at q
      exact q
    have bound := mse_transfer P A ν s u (L*rate n p) (C*relaxed n p) (J*(rate n p)^2)
      (fun t => (raw n p P A data fac t).2) slope un bad
    apply bound.trans
    linarith only [mul_le_mul_of_nonneg_left bgt (add_nonneg (sq_nonneg L) jp),
      mul_nonneg hp r]
  · have one := unit_bound P ν s (curve A s) n (ep.le.trans cent.1)
      (cent.2.trans (sub_le_self _ ep.le))
    apply one.trans
    linarith only [not_lt.mp small,mul_le_mul_of_nonneg_left bgt hp,
      mul_nonneg cp.le r,mul_nonneg (add_nonneg (sq_nonneg L) jp) r]

end SelfNormalized.WildCube.Replica
end
end

/-! ## Coverage -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

/-- The cube root appears only in passing from a second moment to the
probability of a crossing at a data-dependent cutoff. -/
def cubeRate (n p : ℕ) := (relaxed n p) ^ ((1:ℝ)/3)

theorem cube_id (n p : ℕ) [NeZero n] [NeZero p] :
    0 < cubeRate n p ∧ (cubeRate n p)^3 = relaxed n p := by
  have rp := relaxed_pos n p
  unfold cubeRate
  exact ⟨rpow_pos_of_pos rp _,by rw [← Real.rpow_mul_natCast rp.le,
    show (1:ℝ)/3 * ((3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]⟩

/-- A coverage theorem without additional probabilistic inputs. The
observed statistic and the fitted cutoff use exactly the same rows. -/
theorem coverage_all (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ P : RowLaw p, Data S M κ K b ρ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C * cubeRate n p := by
  obtain ⟨C,S,cp,sp,H⟩ := dependent_coverage_from_mse h
  obtain ⟨L,T,lp,_,J⟩ := actual_mse h
  have ep := h.eta_pos
  refine ⟨C+1+2*L+2/η,max S T,by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p _ _ P data
  obtain ⟨d,eq⟩ := cube_id n p
  by_cases small : cubeRate n p ≤ η/2
  · obtain ⟨A,fac⟩ := Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
    have sq : (sqrt (L*relaxed n p))^2 = L * relaxed n p :=
      sq_sqrt (mul_nonneg lp.le (relaxed_pos n p).le)
    have fit : PointwiseMSE (sample P n) ν (curve A) η (sqrt (L*relaxed n p)) := by
      intro s hs
      rw [sq]
      exact J n p P A (data.restrict (le_max_right ..)) fac s hs
    have bd := H n p P A (data.restrict (le_max_left ..)) fac _ _ d small fit
    rw [sq,←eq,show 2*(L*(cubeRate n p)^3)/(cubeRate n p)^2 =
        2*L*cubeRate n p by field_simp; ring] at bd
    have less : (cubeRate n p)^3 ≤ cubeRate n p := by
      simpa using pow_le_pow_of_le_one d.le (show cubeRate n p ≤ 1 by linarith [h.eta_lt])
        (show 1 ≤ 3 by decide)
    linarith only [bd,mul_le_mul_of_nonneg_left less cp.le,
      mul_nonneg (show 0 ≤ 2/η by positivity) d.le]
  · apply (uniform_iff ep h.eta_lt P).mpr
    intro a ha
    have one : 1 ≤ 2/η*cubeRate n p := by rw [div_mul_eq_mul_div,le_div_iff₀ ep]; linarith
    letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
    let E := {x : Rows n p | wildSingle ν .absolute x a}
    change |(sample P n).real E - a| ≤ _
    have unit : |(sample P n).real E - a| ≤ 1 := by
      have lo : 0 ≤ (sample P n).real E := measureReal_nonneg
      have hi : (sample P n).real E ≤ 1 := measureReal_le_one
      exact abs_le.mpr ⟨by linarith [ha.2],by linarith [ha.1]⟩
    exact unit.trans (one.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (by positivity)) d.le))

theorem coverage (h : Parameters ν B η β M κ K b ρ) :
    Upper cubeRate ν η β M κ K b ρ := by
  obtain ⟨C,S,cp,sp,H⟩ := coverage_all h
  exact ⟨C,S,cp,sp,fun n p _ _ _ => H n p⟩

end SelfNormalized.WildCube.Replica
end
end

/-! ## Band -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

open scoped Topology

theorem band_envelope (bp : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p → (p:ℝ) ≤ exp ((n:ℝ)^β) →
      relaxed n p ≤ 136*(n:ℝ)^(-(1-3*β)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (isLittleO_log_rpow_atTop
      (show 0 < β/5 by positivity)).eventuallyLE,eventually_ge_atTop 1] with n hl hn
  intro p hp dim
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 ≤ ell p := add_nonneg zero_le_one (log_nonneg p1)
  have l : ell p ≤ 2*(n:ℝ)^β := by
    have u := log_le_log (zero_lt_one.trans_le p1) dim
    rw [log_exp] at u
    unfold ell
    linarith [one_le_rpow n1 bp.le]
  have q : 1+log n ≤ 2*(n:ℝ)^(β/5) := by
    change ‖log n‖ ≤ ‖(n:ℝ)^(β/5)‖ at hl
    rw [Real.norm_of_nonneg (log_nonneg n1),Real.norm_of_nonneg (by positivity)] at hl
    linarith [one_le_rpow n1 (show 0 ≤ β/5 by positivity)]
  have cap : (1+log n)^5 ≤ 32*(n:ℝ)^β := by
    have z := pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg n1)) q 5
    rw [mul_pow,←rpow_mul_natCast np.le,show β/5*((5:ℕ):ℝ)=β by norm_num] at z
    norm_num at z
    exact z
  have eq : (n:ℝ)^(-(1-3*β)) = ((n:ℝ)^β)^3/n := by
    rw [show -(1-3*β) = β*((3:ℕ):ℝ)-1 by norm_num; ring,rpow_sub np,
      rpow_mul_natCast np.le,rpow_one]
  rw [relaxed,eq,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ np.le
  have q0 := add_nonneg zero_le_one (log_nonneg n1)
  linarith only [pow_le_pow_left₀ lp l 3,
    mul_le_mul (pow_le_pow_left₀ lp l 2) cap (pow_nonneg q0 5) (sq_nonneg _)]

/-- Uniform first-order coverage throughout the exponential band.
The threshold N is independent of p, the row law and the nominal level. -/
theorem consistent (h : Parameters ν B η β M κ K b ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, ∀ [NeZero p], (p:ℝ) ≤ exp ((n:ℝ)^β) →
    ∀ P : RowLaw p, Data S M κ K b ρ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η < ε := by
  obtain ⟨C,S,cp,sp,H⟩ := coverage_all h
  refine ⟨S,sp,?_⟩
  intro ε ep
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tt : Tendsto (fun n : ℕ => C*(136*(n:ℝ)^(-(1-3*β)))^((1:ℝ)/3)) atTop (𝓝 0) := by
    have t := (tendsto_rpow_neg_atTop (show 0 < 1-3*β by linarith [h.beta_lt])).comp ht
    have s := ((t.const_mul 136).rpow_const (Or.inr (show 0 ≤ (1:ℝ)/3 by norm_num))).const_mul C
    simpa only [Function.comp_def,mul_zero,zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] using s
  filter_upwards [tt.eventually (gt_mem_nhds ep),band_envelope h.beta_pos,eventually_ge_atTop 1]
    with n small bound hn
  intro p _ dim P data
  letI : NeZero n := ⟨by omega⟩
  apply (H n p P data).trans_lt
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow (relaxed_pos n p).le
    (bound p (NeZero.pos p) dim) (by norm_num : 0 ≤ (1:ℝ)/3)) cp.le).trans_lt small

end SelfNormalized.WildCube.Replica
end
end

/-! ## Rank -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

/-- The fitted quantile is measured on the Gaussian probability scale.
This bound applies to the same-sample fitted radius under general dependence. -/
theorem rank_error (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → ∀ a ∈ Icc η (1-η),
      (∫ x, |curve A (fitted ν a x) - a| ∂sample P n) ≤ C * sqrt (relaxed n p) := by
  obtain ⟨C,S,cp,sp,H⟩ := actual_mse h
  have ep := h.eta_pos
  refine ⟨10*sqrt C/η,S,by positivity,sp,?_⟩
  intro n p _ _ P A data fac a ha
  have rp := relaxed_pos n p
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  have ref : Reference (curve A) η :=
    ⟨curve_mono A,curve_range A,fun z hz =>
      ⟨factorRadius A z,reference_level P A data.std fac (half_pos ep) hz⟩⟩
  have fit : PointwiseMSE (sample P n) ν (curve A) η (sqrt (C*relaxed n p)) := by
    intro t ht
    rw [sq_sqrt (mul_nonneg cp.le rp.le)]
    exact H n p P A data fac t ht
  apply (rank_displacement ep h.eta_lt (sqrt_pos.mpr (mul_pos cp rp)) ref fit ha).trans_eq
  rw [sqrt_mul cp.le]; ring

end SelfNormalized.WildCube.Replica
end
end

/-! ## Normal -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

open PositiveScalar FractionalClass RareColumns RareMoments

theorem std_zero (p : ℕ) :
    stdRow p 0 0 le_rfl zero_le_one = gaussianRows p := by
  letI := markLaw_probability (le_refl (0:ℝ)) zero_le_one
  have point : latentScalar 0 0 = Prod.snd := by
    ext x
    simp [latentScalar,entry,sigma,PolynomialJoint.shift]
  have one : stdScalar 0 0 = normalRef := by
    rw [← (std_push 0 0).map_eq,point,law,Measure.map_snd_prod,measure_univ,one_smul]
  apply Subtype.ext
  change Measure.pi (fun _ : Fin p => stdScalar 0 0) = iidNormal p
  rw [one]

theorem normal_inputs (n p : ℕ) (S : ℝ) :
    Data S 64 1 1 1 (exp (-(1/48:ℝ))) n (gaussianRows p) ∧
    (∀ i j, (∑ l, (1 : Matrix (Fin p) (Fin p) ℝ) i l *
      (1 : Matrix (Fin p) (Fin p) ℝ) j l) = correl (gaussianRows p) i j) := by
  rw [←std_zero]
  refine ⟨⟨standardized_row le_rfl zero_le_one,?_,identity_spectral le_rfl zero_le_one,?_⟩,?_⟩
  · have t := row_fractional (p:=p) (r:=0) (A:=0) (q:=4) le_rfl zero_le_one (by norm_num) le_rfl
    norm_num at t
    exact t
  · intro J ne _
    have bd := J.card_le_univ
    rw [Fintype.card_fin] at bd
    exact projected_gap (p:=p) (r:=0) (A:=0) le_rfl (by norm_num) (by norm_num) J ne bd
  · intro i j
    rw [identity_correlation]
    simp [Matrix.one_apply,ite_mul,eq_comm]

theorem identity_curve (p : ℕ) :
    curve (1 : Matrix (Fin p) (Fin p) ℝ) = Gaussian.referenceCDF p := by
  funext t
  rw [curve_law,ProjectedSandwich.factorLaw]
  have one : (1 : Matrix (Fin p) (Fin p) ℝ).mulVec = id := funext Matrix.one_mulVec
  rw [one,Measure.map_id]
  rfl

end SelfNormalized.WildCube.Replica
end
end

/-! ## Gaussian Rate -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

open PositiveScalar

/-- For independent standard normal entries the earlier independence proof
converts the fitted rank estimate directly into a square-root coverage bound.
Only assumptions on the weights and on the central levels appear here. -/
theorem normal_coverage (w : matching ν B) (ep : 0 < η) (eu : η < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n p : ℕ) [NeZero p], 2 ≤ n →
      uniformError (gaussianRows p) (wildSingle (n:=n) ν .absolute) η ≤
        K * sqrt (relaxed n p) := by
  have h : Parameters ν B η (1/4) 64 1 1 1 (exp (-(1/48:ℝ))) :=
    ⟨w,ep,eu,by norm_num,by norm_num,by norm_num,zero_lt_one,le_rfl,
      zero_lt_one,(exp_pos _).le,exp_lt_one_iff.mpr (by norm_num)⟩
  obtain ⟨C,S,cp,_,H⟩ := actual_mse h
  have gp := gaussianRectangleConstant_pos
  refine ⟨1+gaussianRectangleConstant+10*sqrt C/η,by positivity,?_⟩
  intro n p _ hn
  letI : NeZero n := ⟨by omega⟩
  have rp := relaxed_pos n p
  by_cases sm : relaxed n p ≤ 1
  · obtain ⟨d,f⟩ := normal_inputs n p S
    have law := H n p _ 1 d f
    rw [identity_curve] at law
    have fit : PointwiseMSE (Gaussian.arrayLaw n p) ν (Gaussian.referenceCDF p) η
        (sqrt (C*relaxed n p)) := by
      intro t ht
      rw [sq_sqrt (mul_nonneg cp.le rp.le)]
      exact law t ht
    have cmp := Gaussian.gaussian_coverage_from_mse hn ep eu (sqrt_pos.mpr (mul_pos cp rp)) fit
    rw [sqrt_mul cp.le,mul_div_assoc,show 10*(sqrt C*sqrt (relaxed n p))/η =
        (10*sqrt C/η)*sqrt (relaxed n p) by ring] at cmp
    have one : 1 ≤ ell p := le_add_of_nonneg_right
      (log_nonneg (by exact_mod_cast NeZero.pos p))
    have nn : 0 ≤ 1+log n := add_nonneg zero_le_one
      (log_nonneg (by exact_mod_cast NeZero.pos n))
    have ell_bd : (ell p)^2/(n:ℝ) ≤ relaxed n p :=
      div_le_div_of_nonneg_right ((pow_le_pow_right₀ one (show 2 ≤ 3 by decide)).trans
        (le_add_of_nonneg_right (by positivity))) (Nat.cast_nonneg _)
    have rs : relaxed n p ≤ sqrt (relaxed n p) := by
      nlinarith only [sq_sqrt rp.le,sqrt_nonneg (relaxed n p),mul_le_mul_of_nonneg_left sm rp.le]
    linarith only [cmp,mul_le_mul_of_nonneg_left (ell_bd.trans rs) gp.le,
      sqrt_nonneg (relaxed n p)]
  · have one : 1 ≤ sqrt (relaxed n p) := one_le_sqrt.mpr (le_of_not_ge sm)
    apply (uniform_iff ep eu (gaussianRows p)).mpr
    intro a ha
    let E := {x : Rows n p | wildSingle ν .absolute x a}
    change |(Gaussian.arrayLaw n p).real E - a| ≤ _
    have lo : 0 ≤ (Gaussian.arrayLaw n p).real E := measureReal_nonneg
    have hi : (Gaussian.arrayLaw n p).real E ≤ 1 := measureReal_le_one
    have un : |(Gaussian.arrayLaw n p).real E - a| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ha.2],by linarith [ha.1]⟩
    exact un.trans (one.trans (le_mul_of_one_le_left (sqrt_nonneg _)
      (by linarith [show 0 ≤ 10*sqrt C/η by positivity])))

end SelfNormalized.WildCube.Replica
end
end

/-! ## Residual -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

open Grid Endpoint

/-- By the two-run bound the square field of Checks can be dropped.
This expresses only the remaining estimates, not consequences of Parameters. -/
structure Residual {p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (P : RowLaw p)
    (n : ℕ) (R : ℝ → ℝ) (η a r : ℝ) : Prop where
  mean : |(∫ x, wildCDF ν (R a) x ∂sample P n) - a| ≤ r
  upper : Steps (sample P n) n (step η n) r (up ν R a (step η n))
  lower : Steps (sample P n) n (step η n) r (down ν R a (step η n))
  dep : cost P ν n n a (outerGrid R n) ≤ r

def Remaining (ν : ProbabilityMeasure ℝ) (η β M κ K b ρ : ℝ) : Prop :=
  ∃ L T : ℝ, 0 < L ∧ 0 < T ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    (p : ℝ) ≤ exp ((n : ℝ)^β) → ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
      Data T M κ K b ρ n P → (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
      ∀ a ∈ Icc η (1-η), Residual ν P n (factorRadius A) η a (L*relaxed n p)

theorem recover_checks (h : Parameters ν B η β M κ K b ρ)
    (r : Remaining ν η β M κ K b ρ) :
    FixedRadiusEstimates ν η β M κ K b ρ := by
  obtain ⟨C,S,cp,sp,H⟩ := actual_mse h
  obtain ⟨L,T,lp,_,J⟩ := r
  refine ⟨C+L,max S T,add_pos cp lp,sp.trans_le (le_max_left ..),?_⟩
  intro n p _ _ dim P A data fac a ha
  have j := J n p dim P A (data.restrict (le_max_right ..)) fac a ha
  have eq : curve A (factorRadius A a) = a := reference_level P A data.std fac h.eta_pos ha
  have e := h.eta_pos
  have m := H n p P A (data.restrict (le_max_left ..)) fac (factorRadius A a)
    (by rw [eq]; exact ⟨by linarith [ha.1],by linarith [ha.2]⟩)
  rw [eq] at m
  have pos := (relaxed_pos n p).le
  have left := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a:=C) lp.le) pos
  have right := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (a:=L) (b:=C) cp.le) pos
  have mono {F : ℕ → Rows n p → ℝ}
      (hh : Steps (sample P n) n (step η n) (L*relaxed n p) F) :
      Steps (sample P n) n (step η n) ((C+L)*relaxed n p) F := by
    intro i hi
    exact ⟨(hh i hi).1,(hh i hi).2.trans (mul_le_mul_of_nonneg_right right (sq_nonneg _))⟩
  exact ⟨j.mean.trans right,m.trans left,mono j.upper,mono j.lower,j.dep.trans right⟩

/-- Conditional second-order result. Only the preceding residual estimates
are assumed, and the mean-square error is supplied by actual_mse. -/
theorem second_order_if (h : Parameters ν B η β M κ K b ρ)
    (r : Remaining ν η β M κ K b ρ) :
    Upper gridRate ν η β M κ K b ρ := upper_of_fixed_radii h (recover_checks h r)

end SelfNormalized.WildCube.Replica
end
end
