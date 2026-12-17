import Theorem43SingleMoments

/-!
# Theorem 4.3. Concentration and signed bias of the single wild bootstrap

The main namespace is SelfNormalized.WildCube.Concentration. The statistic
is the maximum of absolute self-normalized sums. A common bounded multiplier
is applied to each centered row, and every denominator is recomputed.
For L = 1 + log p, set R = (L³ + L² (1 + log n)⁵)/n.

* ratio_tail and column_tail give a uniform inequality conditional on the data.
* variance treats independent columns of arbitrary marginal law.
* overlap_variance handles shared independent factors with overlapping supports.
* gaussian_bias controls the signed mean error for Gaussian rows by C R.
* gaussian_second_order and along_exponential prove C R coverage bounds for
  independent Gaussian entries in the specified dimension ranges.
* dependent_second_order and dependent_exponential extend the bound to
  dependent Gaussian columns with quantitative support and dimension bounds.
* polynomial_rate and polynomial_exponential cover independent coordinates or
  sparse factors with non-Gaussian data, with a larger error.
* gaussian_limit_of_scalar proves a sufficient condition for the signed limit.
  ScalarTail is an explicit premise, not a derived estimate.

This module does not establish the unrestricted upper bound or the unconditional
Gaussian limit in Theorem43Single. See README.md for scope and dependencies.
-/

/-! ## Exponential -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

theorem mgf_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {D s c : ℝ}
    (f : ℝ → ℝ) (mf : Measurable f) (zero : (∫ x, f x ∂μ) = 0)
    (bound : ∀ᵐ x ∂μ, |f x| ≤ D) (dp : 1 ≤ D)
    (sp : 0 ≤ s) (sd : s*D ≤ 1) (hc : |c| ≤ 1) :
    0 < (∫ x, exp (s*(c*f x)) ∂μ) ∧
    (∫ x, exp (s*(c*f x)) ∂μ) ≤ exp (s^2*D^2*c^2) := by
  have d0 := zero_le_one.trans dp
  have h : ∀ᵐ x ∂μ, |s*(c*f x)| ≤ s*D*|c| := by
    filter_upwards [bound] with x hx
    rw [abs_mul,abs_mul,abs_of_nonneg sp,←mul_assoc,mul_right_comm s |c|]
    gcongr
  have k : s*D*|c| ≤ 1 := (mul_le_mul_of_nonneg_left hc (mul_nonneg sp d0)).trans
    (by simpa using sd)
  have fi : Integrable f μ := (integrable_const D).mono' mf.aestronglyMeasurable bound
  have ei : Integrable (fun x => exp (s*(c*f x))) μ := by
    apply (integrable_const (exp 1)).mono' (show Measurable (fun x => exp (s*(c*f x))) by fun_prop).aestronglyMeasurable
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hx.trans k))
  have i : Integrable (fun x => 1+s*(c*f x)) μ :=
    (integrable_const _).add ((fi.const_mul c).const_mul s)
  have b : (∫ x, exp (s*(c*f x)) ∂μ) ≤
      ∫ x, (1+s*(c*f x))+s^2*D^2*c^2 ∂μ := by
    apply integral_mono_ae ei (i.add (integrable_const _))
    filter_upwards [h] with x hx
    have v := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow (s*D) |c|,mul_pow s D,sq_abs] at v
    simp only [Pi.add_apply]
    linarith only [v,(le_abs_self _).trans (abs_exp_sub_one_sub_id_le (hx.trans k))]
  rw [integral_add i (integrable_const _),
    integral_add (integrable_const _) ((fi.const_mul c).const_mul s),
    integral_const_mul,integral_const_mul,zero,integral_const,integral_const] at b
  simp only [mul_zero,add_zero,measureReal_univ_eq_one,one_smul] at b
  exact ⟨integral_exp_pos ei,b.trans ((add_comm ..).le.trans (add_one_le_exp _))⟩

/-- A Chernoff estimate with a coefficient-dependent variance budget. -/
theorem bounded_sum {D k : ℝ} (dp : 1 ≤ D) (ν : ProbabilityMeasure ℝ)
    (f : ℝ → ℝ) (mf : Measurable f) (zero : (∫ x, f x ∂(ν : Measure ℝ)) = 0)
    (bound : ∀ᵐ x ∂(ν : Measure ℝ), |f x| ≤ D)
    (c : Fin n → ℝ) (hc : ∀ i, |c i| ≤ 1) (sum : ∑ i, (c i)^2 ≤ k) :
    (weights ν n).real {w | k/2 ≤ ∑ i, c i * f (w i)} ≤ exp (-(k/(16*D^2))) := by
  let s := 1/(4*D^2)
  have d0 : 0 < D := zero_lt_one.trans_le dp
  have sp : 0 < s := by unfold s; positivity
  have sd : s * D ≤ 1 := by
    unfold s
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  let T := fun w : Fin n → ℝ => ∑ i, c i*f (w i)
  let A := fun i => ∫ x, exp (s*(c i*f x)) ∂(ν : Measure ℝ)
  have eq : mgf T (weights ν n) s = ∏ i, A i := by
    simp only [mgf,T,Finset.mul_sum,Real.exp_sum]
    exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => ℝ)
      (fun i x => exp (s*(c i*f x))) (fun _ => ⟨(ν : Measure ℝ)⟩)
      (fun _ => inferInstanceAs (SigmaFinite (ν : Measure ℝ)))
  have each (i : Fin n) := mgf_one f mf zero bound dp sp.le sd (hc i)
  have pos : 0 < mgf T (weights ν n) s := by
    rw [eq]
    exact Finset.prod_pos (fun i _ => (each i).1)
  have cap : mgf T (weights ν n) s ≤ exp (s^2*D^2*k) := by
    rw [eq]
    apply (Finset.prod_le_prod (fun i _ => (each i).1.le) (fun i _ => (each i).2)).trans
    rw [← Real.exp_sum,← Finset.mul_sum]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left sum (by positivity))
  apply ((measure_ge_le_exp_mul_mgf (μ:=weights ν n) (X:=T) (k/2) sp.le (mgf_pos_iff.mp pos)).trans
    (mul_le_mul_of_nonneg_left cap (exp_nonneg _))).trans_eq
  rw [←exp_add]
  congr 1
  unfold s
  field_simp
  ring

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Cap -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

def shrink (x : ℝ) := x / max 1 |x|
def remainder (x : ℝ) := 1 - 1 / max 1 |x|
def power (v : Fin n → ℝ) := ∑ i, (v i)^2
def loadAt (y : Fin n → ℝ) (a : ℝ) := power (fun i => shrink (a*y i))
def ratio (y w : Fin n → ℝ) := |(∑ i, w i*y i)/sqrt (∑ i, (w i*y i)^2)|

theorem shrink_le (x : ℝ) : |shrink x| ≤ 1 ∧ |shrink x| ≤ |x| := by
  have m : 0 < max 1 |x| := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  rw [shrink,abs_div,abs_of_pos m]
  exact ⟨div_le_one_of_le₀ (le_max_right ..) m.le,div_le_self (abs_nonneg _) (le_max_left ..)⟩

theorem rem_sq (x : ℝ) : (remainder x)^2 ≤ (shrink x)^2 := by
  by_cases b : |x| ≤ 1
  · simp [remainder,shrink,max_eq_left b,sq_nonneg]
  · have gt := lt_of_not_ge b
    have pos : 0 < |x| := zero_lt_one.trans gt
    have e : (shrink x)^2 = 1 := by
      rw [←sq_abs,shrink,abs_div,max_eq_right gt.le,abs_abs,div_self pos.ne',one_pow]
    have h : 1/|x| ≤ 1 := div_le_one_of_le₀ gt.le pos.le
    rw [e,remainder,max_eq_right gt.le]
    exact pow_le_one₀ (by linarith) (by linarith [one_div_pos.mpr pos])

theorem cs (x y : Fin n → ℝ) :
    |∑ i, x i*y i| ≤ sqrt (power x)*sqrt (power y) := by
  rw [←sqrt_mul (show 0 ≤ power x by unfold power; positivity)]
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

theorem choose_scale {y w : Fin n → ℝ} (tp : 0 < t) (high : t < ratio y w) :
    ∃ a : ℝ, 0 < a ∧ loadAt y a = (t/3)^2 := by
  let A := ∑ i, |y i|⁻¹
  have an : 0 ≤ A := by unfold A; positivity
  let f := fun i => if y i = 0 then (0:ℝ) else 1
  have eq (i : Fin n) : (shrink (A*y i))^2 = (f i)^2 := by
    by_cases zero : y i = 0
    · simp [zero,shrink,f]
    have yi : 0 < |y i| := abs_pos.mpr zero
    have low : |y i|⁻¹ ≤ A := Finset.single_le_sum
      (f:=fun i => |y i|⁻¹) (fun _ _ => by positivity) (Finset.mem_univ _)
    have ge : 1 ≤ |A*y i| := by
      rw [abs_mul,abs_of_nonneg an]
      exact (inv_mul_cancel₀ yi.ne').symm.le.trans (mul_le_mul_of_nonneg_right low yi.le)
    rw [← sq_abs,shrink,abs_div,max_eq_right ge,abs_abs,
      div_self (zero_lt_one.trans_le ge).ne']
    simp [f,zero]
  have big : t < sqrt (loadAt y A) := by
    rw [loadAt,power]
    simp_rw [eq]
    apply high.trans_le
    let v := fun i => w i*y i
    have same : (∑ i, f i*v i) = ∑ i, v i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases b : y i = 0 <;> simp [v,f,b]
    have bd := cs f v
    rw [same] at bd
    change |(∑ i, v i)/sqrt (power v)| ≤ sqrt (power f)
    rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
    rcases (sqrt_nonneg (power v)).eq_or_lt with e|e
    · rw [←e,div_zero]; positivity
    · exact (div_le_iff₀ e).mpr bd
  have cont : Continuous (loadAt y) := by
    unfold loadAt power shrink
    refine continuous_finset_sum _ (fun i _ => Continuous.pow (Continuous.div
      (by fun_prop) (by fun_prop) ?_) 2)
    exact fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  have lo : loadAt y 0 = 0 := by simp [loadAt,power,shrink]
  have b : (t/3)^2 ≤ loadAt y A := by
    nlinarith [sq_sqrt (show 0 ≤ loadAt y A by unfold loadAt power; positivity)]
  obtain ⟨a,ha,eqn⟩ := intermediate_value_Icc an cont.continuousOn
    (show (t/3)^2 ∈ Icc (loadAt y 0) (loadAt y A) from ⟨lo.trans_le (sq_nonneg _),b⟩)
  refine ⟨a,ha.1.lt_of_ne ?_,eqn⟩
  rintro rfl
  linarith [sq_pos_of_pos tp]

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Split -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

theorem ratio_scale (y w : Fin n → ℝ) {a : ℝ} (ap : 0 < a) :
    ratio (fun i => a*y i) w = ratio y w := by
  have f (i : Fin n) : w i*(a*y i) = a*(w i*y i) := by ring
  unfold ratio
  simp_rw [f, mul_pow,← Finset.mul_sum]
  rw [sqrt_mul (sq_nonneg a),sqrt_sq ap.le,mul_div_mul_left _ _ ap.ne']

theorem split_high (y w : Fin n → ℝ) (tp : 0 < t) (high : t < ratio y w)
    (e : loadAt y 1 = (t/3)^2) :
    let v := fun i => shrink (y i)
    let k := (t/3)^2
    (k/2 ≤ ∑ i, v i*w i) ∨ (k/2 ≤ ∑ i, v i*(-w i)) ∨
    (k/2 ≤ ∑ i, (v i)^2*(1-(w i)^2)) := by
  intro v k
  have eq : power v = k := by simpa only [loadAt,one_mul] using e
  let z := fun i => w i*y i
  let d := sqrt (power z)
  let r := fun i => remainder (y i)
  have h : power r ≤ power v := Finset.sum_le_sum (fun i _ => rem_sq _)
  have dl : (∑ i, (v i)^2*(w i)^2) ≤ power z := by
    apply Finset.sum_le_sum
    intro i _
    rw [show (z i)^2 = (y i)^2*(w i)^2 by unfold z;ring]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (shrink_le (y i)).2 2
  have h' : sqrt (power r) ≤ t/3 := sqrt_le_iff.mpr ⟨by positivity,h.trans_eq eq⟩
  have rb := (cs r z).trans (mul_le_mul_of_nonneg_right h' (sqrt_nonneg _))
  have id : (∑ i, v i*w i) + (∑ i, r i*z i) = ∑ i, z i := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold v z r shrink remainder
    ring
  change t < |(∑ i, z i)/d| at high
  have dn : 0 ≤ d := sqrt_nonneg _
  rw [abs_div,abs_of_nonneg dn] at high
  have dp : 0 < d := dn.lt_of_ne (by intro b; rw [←b,div_zero] at high; linarith)
  have hi := (lt_div_iff₀ dp).mp high
  by_contra! low
  rcases low with ⟨pos,neg,bot⟩
  simp only [mul_neg,Finset.sum_neg_distrib] at neg
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib] at bot
  change power v - _ < k/2 at bot
  rw [eq] at bot
  have t6 : t/6 ≤ d := le_sqrt_of_sq_le (by unfold k at bot; nlinarith)
  have lin : |∑ i, v i*w i| ≤ k/2 := abs_le.mpr ⟨by linarith,pos.le⟩
  have bd : |∑ i, z i| ≤ k/2 + t/3*d := by
    rw [←id]
    exact (abs_add_le ..).trans (add_le_add lin rb)
  unfold k at bd
  nlinarith

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Tail -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

def slope (B : ℝ) := 1/(144*(1+B^2)^2)
def price (B t : ℝ) := 3*exp (-(slope B * t^2))
theorem slope_pos (B : ℝ) : 0 < slope B := by unfold slope; positivity

/-- Conditional on any realized column, with no assumption on its leverage.
Only the first two moments and the support bound on the weights are used. -/
theorem ratio_tail (zero : (∫ x, x ∂(ν : Measure ℝ)) = 0)
    (unit : (∫ x, x^2 ∂(ν : Measure ℝ)) = 1)
    (b : ∀ᵐ x ∂(ν : Measure ℝ), |x| ≤ B) (tp : 0 < t) (y : Fin n → ℝ) :
    (weights ν n).real {w | t < ratio y w} ≤ price B t := by
  by_cases ne : ∃ w, t < ratio y w
  · obtain ⟨w,high⟩ := ne
    obtain ⟨a,ap,e⟩ := choose_scale tp high
    let D := 1+B^2
    let k := (t/3)^2
    let v := fun i => shrink (a*y i)
    have d : 1 ≤ D := le_add_of_nonneg_right (sq_nonneg _)
    have m (i) : |v i| ≤ 1 := (shrink_le _).1
    have m2 (i) : |(v i)^2| ≤ 1 := by
      rw [←sq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (abs_nonneg _) (m i)
    have s : ∑ i, v i^2 ≤ k := e.le
    have s2 : ∑ i, (v i^2)^2 ≤ k := by
      apply le_trans _ s
      apply Finset.sum_le_sum
      intro i _
      have h := (le_abs_self _).trans (m2 i)
      nlinarith only [h,sq_nonneg (v i)]
    have bi : ∀ᵐ x ∂(ν : Measure ℝ), |x| ≤ D := b.mono (fun _ l =>
      l.trans (show B ≤ 1+B^2 by nlinarith [sq_nonneg (B-1/2)]))
    have bb : ∀ᵐ x ∂(ν : Measure ℝ), |1-x^2| ≤ D := by
      filter_upwards [b] with x hx
      have r := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs] at r
      unfold D
      exact abs_le.mpr ⟨by linarith,by nlinarith⟩
    have sqi : Integrable (fun x => x^2) (ν : Measure ℝ) := by
      by_contra bad
      rw [integral_undef bad] at unit
      exact zero_ne_one unit
    have z : (∫ x, 1-x^2 ∂(ν : Measure ℝ)) = 0 := by
      rw [integral_sub (integrable_const _) sqi,unit,integral_const]
      simp
    have l := bounded_sum d ν (fun x => x) measurable_id zero bi v m s
    have r := bounded_sum d ν (fun x => -x) measurable_id.neg
      (by rw [integral_neg,zero,neg_zero]) (bi.mono (fun _ h => by rwa [abs_neg])) v m s
    have u := bounded_sum d ν (fun x => 1-x^2) (by fun_prop) z bb (fun i => v i^2) m2 s2
    have en : loadAt (fun i => a*y i) 1 = (t/3)^2 := by
      simpa only [loadAt,one_mul] using e
    have combine {E F : Set (Fin n → ℝ)} {f g : ℝ} (l : (weights ν n).real E ≤ f)
        (r : (weights ν n).real F ≤ g) : (weights ν n).real (E ∪ F) ≤ f+g :=
      (measureReal_union_le _ _).trans (add_le_add l r)
    apply le_trans _ ((combine l (combine r u)).trans_eq
      (show _ = price B t by
        rw [price,show -(k/(16*D^2)) = -(slope B*t^2) by unfold k D slope; field_simp;ring];ring))
    apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw
    change t < ratio y w at hw
    exact split_high (fun i => a*y i) w tp (hw.trans_eq (ratio_scale y w ap).symm) en
  · rw [show {w | t < ratio y w} = ∅ by ext w;exact iff_of_false (fun h => ne ⟨w,h⟩) id,
      measureReal_empty]
    unfold price; positivity

theorem column_tail (h : matching ν B) (tp : 0 < t) (z : Fin n → ℝ) :
    (weights ν n).real {w | t < score w z} ≤ price B t :=
  ratio_tail h.2.2.1 h.2.2.2.1 h.2.1 tp (fun i => z i-(∑ k, z k)/(n:ℝ))

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Products -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open Finset

/-- A product comparison which avoids losing a factor p. The coefficient
of the one-column error is the product of the other pass probabilities. -/
def single (s : Finset (Fin p)) (q d : Fin p → ℝ) :=
  ∑ i ∈ s, d i * ∏ j ∈ s.erase i, q j

theorem single_insert {s : Finset (Fin p)} {i : Fin p} (hi : i ∉ s) (q d : Fin p → ℝ) :
    single (insert i s) q d = d i * (∏ j ∈ s, q j) + q i * single s q d := by
  rw [single,sum_insert hi,erase_insert hi,single,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have ne : j ≠ i := ne_of_mem_of_not_mem hj hi
  rw [erase_insert_of_ne ne.symm,Finset.prod_insert (show i ∉ s.erase j from fun h => hi ((erase_subset j s) h))]
  ring

theorem single_price (s : Finset (Fin p)) (q : Fin p → ℝ) (mem : ∀ i, q i ∈ Icc (0:ℝ) 1) :
    single s q (fun i => 1-q i) + (∏ i ∈ s, q i) ≤ 1 := by
  induction s using Finset.induction with
  | empty => simp [single]
  | @insert i s hi ih =>
    rw [single_insert hi, prod_insert hi]
    have prod : (∏ j ∈ s, q j) ≤ 1 :=
      prod_le_one (fun j _ => (mem j).1) (fun j _ => (mem j).2)
    linarith only [mul_le_mul_of_nonneg_left ih (mem i).1,
      mul_le_mul_of_nonneg_left prod (sub_nonneg.mpr (mem i).2)]

theorem prod_comparison (s : Finset (Fin p)) (q f g d : Fin p → ℝ)
    (qn : ∀ i, 0 ≤ q i) (fnn : ∀ i, 0 ≤ f i) (gn : ∀ i, 0 ≤ g i)
    (fq : ∀ i, f i ≤ q i) (gq : ∀ i, g i ≤ q i)
    (dn : ∀ i, 0 ≤ d i) (price : ∀ i, f i-g i ≤ d i) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ≤ single s q d := by
  induction s using Finset.induction with
  | empty => simp [single]
  | @insert i s hi ih =>
    rw [single_insert hi,prod_insert hi,prod_insert hi]
    have np := prod_nonneg (s:=s) (fun j _ => fnn j)
    have fs := prod_le_prod (s:=s) (fun j _ => fnn j) (fun j _ => fq j)
    have sn : 0 ≤ single s q d :=
      sum_nonneg (fun j _ => mul_nonneg (dn j) (prod_nonneg fun k _ => qn k))
    linarith only [mul_le_mul_of_nonneg_right (price i) np,
      mul_le_mul_of_nonneg_left fs (dn i),mul_le_mul_of_nonneg_left ih (gn i),
      mul_le_mul_of_nonneg_right (gq i) sn]

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Intersection -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) (ν' : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν']

def sectionAt (S : Set (X × W)) (w : W) : Set X := {x | (x,w) ∈ S}

theorem section_meas {S : Set (X × W)} (m : MeasurableSet S) (w : W) :
    MeasurableSet (sectionAt S w) := m.preimage (measurable_id.prodMk measurable_const)

theorem sections_int {S : Set (X × W)} (m : MeasurableSet S) :
    Integrable (fun w => μ.real (sectionAt S w)) ν' :=
  (slice ν' μ _ (m.preimage measurable_swap)).1

def bothFail (S : Set (X × W)) (w v : W) := (sectionAt S w)ᶜ ∩ (sectionAt S v)ᶜ

theorem section_cov {S : Set (X × W)} (m : MeasurableSet S) (w v : W) :
    μ.real (sectionAt S w ∩ sectionAt S v) -
      μ.real (sectionAt S w) * μ.real (sectionAt S v) ≤ μ.real (bothFail S w v) := by
  have h := measureReal_union_add_inter (μ:=μ) (s:=sectionAt S w) (section_meas m v)
  rw [bothFail,←compl_union,measureReal_compl ((section_meas m w).union (section_meas m v)),
    measureReal_univ_eq_one]
  have l : μ.real (sectionAt S w) ≤ 1 := measureReal_le_one
  have r : μ.real (sectionAt S v) ≤ 1 := measureReal_le_one
  linarith only [h,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]

theorem mean_both {S : Set (X × W)} {δ : ℝ} (m : MeasurableSet S)
    (cap : ∀ x, ν'.real {v | (x,v) ∉ S} ≤ δ) (w : W) :
    Integrable (fun v => μ.real (bothFail S w v)) ν' ∧
    (∫ v, μ.real (bothFail S w v) ∂ν') ≤ δ*(1-μ.real (sectionAt S w)) := by
  let E := {z : W × X | (z.2,w) ∉ S ∧ (z.2,z.1) ∉ S}
  have e : MeasurableSet E := (m.compl.preimage (measurable_snd.prodMk measurable_const)).inter
    (m.compl.preimage measurable_swap)
  obtain ⟨i,eq⟩ := switch ν' μ E e
  refine ⟨i,eq.trans_le ?_⟩
  have f := (integrable_const (μ:=μ) δ).indicator (section_meas m w).compl
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => measureReal_nonneg)) f ?_).trans_eq
  · rw [integral_indicator (section_meas m w).compl,setIntegral_const,
      measureReal_compl (section_meas m w),measureReal_univ_eq_one,smul_eq_mul,mul_comm]
  · filter_upwards with x
    by_cases h : x ∈ sectionAt S w
    · rw [indicator_of_not_mem (show x ∉ (sectionAt S w)ᶜ from fun hh => hh h)]
      change (x,w) ∈ S at h
      change ν'.real {v | (x,w) ∉ S ∧ (x,v) ∉ S} ≤ 0
      simp [h]
    · rw [indicator_of_mem (mem_compl h)]
      exact (measureReal_mono (fun _ hh => hh.2)).trans (cap x)

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Factor -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) (N : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure N]

theorem single_integral {S : Fin p → Set (X × W)} {δ : ℝ} (d : 0 ≤ δ)
    (m : ∀ i, MeasurableSet (S i)) (cap : ∀ i x, N.real {v | (x,v) ∉ S i} ≤ δ) (w : W) :
    let q := fun i => μ.real (sectionAt (S i) w)
    let f := fun v => single Finset.univ q (fun i => μ.real (bothFail (S i) w v))
    Integrable f N ∧ (∫ v, f v ∂N) ≤ δ := by
  intro q f
  have z (i : Fin p) : 0 ≤ q i := measureReal_nonneg
  have one (i : Fin p) : q i ≤ 1 := measureReal_le_one
  let b := fun i => ∏ j ∈ Finset.univ.erase i, q j
  have bn (i) : 0 ≤ b i := Finset.prod_nonneg fun _ _ => z _
  have M (i : Fin p) := mean_both μ N (m i) (cap i) w
  have I (i : Fin p) (_ : i ∈ Finset.univ) :=
    (M i).1.mul_const (b i)
  refine ⟨integrable_finset_sum _ I,?_⟩
  change (∫ v, ∑ i, μ.real (bothFail (S i) w v)*b i ∂N) ≤ _
  rw [integral_finset_sum _ I]
  simp_rw [integral_mul_const]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_right (M i).2 (bn i)).trans
  have l : single Finset.univ q (fun i => 1-q i) ≤ 1 :=
    (le_add_of_nonneg_right (Finset.prod_nonneg fun _ _ => z _)).trans
      (single_price _ q (fun i => ⟨z i,one i⟩))
  simp_rw [mul_assoc]
  rw [←Finset.mul_sum]
  exact mul_le_of_le_one_right d l

/-- The two identities only concern deterministic multiplier draws.
In particular, different coordinates may have different column laws. -/
structure Factors (E : Set (X × W)) (S : Fin p → Set (X × W)) : Prop where
  full : MeasurableSet E
  meas : ∀ i, MeasurableSet (S i)
  one : ∀ w, μ.real (sectionAt E w) = ∏ i, μ.real (sectionAt (S i) w)
  two : ∀ w v, μ.real (sectionAt E w ∩ sectionAt E v) =
    ∏ i, μ.real (sectionAt (S i) w ∩ sectionAt (S i) v)

theorem averaged_pair {E : Set (X × W)} {S : Fin p → Set (X × W)}
    (h : Factors μ E S) {δ : ℝ} (d : 0 ≤ δ)
    (cap : ∀ i x, N.real {v | (x,v) ∉ S i} ≤ δ) (w : W) :
    (∫ v, μ.real (sectionAt E w ∩ sectionAt E v) ∂N) ≤
      μ.real (sectionAt E w) * (∫ v, μ.real (sectionAt E v) ∂N) + δ := by
  let q := fun i => μ.real (sectionAt (S i) w)
  let Z := fun v => single Finset.univ q (fun i => μ.real (bothFail (S i) w v))
  have L := single_integral μ N d h.meas cap w
  have zi : Integrable Z N := L.1
  have i := (sections_int μ N h.full).const_mul (μ.real (sectionAt E w))
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => measureReal_nonneg)) (i.add zi) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add i zi,integral_const_mul]
    exact add_le_add le_rfl L.2
  filter_upwards with v
  rw [Pi.add_apply,h.two,h.one,h.one,←Finset.prod_mul_distrib,← sub_le_iff_le_add']
  exact prod_comparison _ q _ _ _ (fun i => measureReal_nonneg)
    (fun i => measureReal_nonneg) (fun i => mul_nonneg measureReal_nonneg measureReal_nonneg)
    (fun i => measureReal_mono inter_subset_left)
    (fun i => mul_le_of_le_one_right measureReal_nonneg measureReal_le_one)
    (fun i => measureReal_nonneg) (fun i => section_cov μ (h.meas i) w v)

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Variance -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) (N : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure N]

theorem factor_variance {E : Set (X × W)} {S : Fin p → Set (X × W)}
    (h : Factors μ E S) {δ : ℝ} (d : 0 ≤ δ)
    (cap : ∀ i x, N.real {v | (x,v) ∉ S i} ≤ δ) :
    let F := fun x => N.real (Prod.mk x ⁻¹' E)
    (∫ x, (F x - (∫ y, F y ∂μ))^2 ∂μ) ≤ δ := by
  intro F
  let m := ∫ x, F x ∂μ
  let g := fun w => μ.real (sectionAt E w)
  let R := fun wv : W × W => μ.real (sectionAt E wv.1 ∩ sectionAt E wv.2)
  have im : Integrable F μ := (switch μ N _ h.full).1
  have gm : m = ∫ w, g w ∂N := (switch μ N _ h.full).2
  have gi : Integrable g N := sections_int μ N h.full
  have ri : Integrable R (N.prod N) := by
    let A := {z : (W × W) × X | (z.2,z.1.1) ∈ E ∧ (z.2,z.1.2) ∈ E}
    have me : MeasurableSet A :=
      (h.full.preimage (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).inter
      (h.full.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (slice (N.prod N) μ A me).1
  have bd : (∫ wv, R wv ∂N.prod N) ≤ m*m + δ := by
    rw [integral_prod R ri]
    have i : Integrable (fun w => g w*m+δ) N := (gi.mul_const m).add (integrable_const _)
    apply (integral_mono ri.integral_prod_left i ?_).trans_eq
    · rw [integral_add (gi.mul_const m) (integrable_const _),integral_mul_const,
        integral_const,measureReal_univ_eq_one,one_smul,gm]
    · intro w
      change _ ≤ g w*m+δ
      rw [gm]
      exact averaged_pair μ N h d cap w
  have prod := switch_product μ N E E h.full h.full
  have ji : Integrable (fun x => F x*F x) μ := prod.1
  have jj : (∫ x, F x*F x ∂μ) = ∫ wv, R wv ∂N.prod N := prod.2
  have eq (x) : (F x - m)^2 = F x*F x - (2*m)*F x + m^2 := by ring
  change (∫ x, (F x-m)^2 ∂μ) ≤ _
  simp_rw [eq]
  have ii : Integrable (fun x => F x*F x-(2*m)*F x) μ := ji.sub (im.const_mul _)
  rw [integral_add ii (integrable_const _),integral_sub ji (im.const_mul _),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,jj]
  change (∫ wv, R wv ∂N.prod N) - (2*m)*m + m^2 ≤ δ
  linarith only [bd]

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Matrix -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

def flat (n p : ℕ) : Rows n p ≃ᵐ (Fin n × Fin p → ℝ) :=
  { toFun := fun x q => x q.1 q.2
    invFun := fun y i j => y (i,j)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    measurable_toFun := by change Measurable (fun x : Rows n p => fun q : Fin n × Fin p => x q.1 q.2); fun_prop
    measurable_invFun := by change Measurable (fun y : Fin n × Fin p → ℝ => fun i j => y (i,j)); fun_prop }

theorem flat_law (Q : Fin n → Fin p → ProbabilityMeasure ℝ) :
    MeasurePreserving (flat n p)
      (Measure.pi fun i => Measure.pi fun j => (Q i j : Measure ℝ))
      (Measure.pi fun z : Fin n × Fin p => (Q z.1 z.2 : Measure ℝ)) := by
  refine ⟨(flat n p).measurable,(Measure.pi_eq (fun S hS => ?_)).symm⟩
  rw [Measure.map_apply (flat n p).measurable (MeasurableSet.univ_pi hS)]
  have e : flat n p ⁻¹' (Set.univ.pi S) = Set.univ.pi (fun i : Fin n =>
      Set.univ.pi (fun j : Fin p => S (i,j))) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi,flat,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk]
    exact ⟨fun h i j => h (i,j), fun h q => h q.1 q.2⟩
  rw [e,Measure.pi_pi]
  simp only [Measure.pi_pi,Fintype.prod_prod_type]

def productRow (Q : Fin p → ProbabilityMeasure ℝ) : RowLaw p :=
  ⟨Measure.pi fun j => (Q j : Measure ℝ),inferInstance⟩

theorem transpose (Q : Fin p → ProbabilityMeasure ℝ) (n : ℕ) :
    MeasurePreserving (fun x : Rows n p => fun j i => x i j)
      (sample (productRow Q) n) (Measure.pi fun j => weights (Q j) n) := by
  have sw := measurePreserving_piCongrLeft (fun q : Fin p × Fin n => (Q q.1 : Measure ℝ))
    (Equiv.prodComm (Fin n) (Fin p))
  exact ((flat_law (fun j (_ : Fin n) => Q j)).symm).comp
    (sw.comp (flat_law (fun (_ : Fin n) j => Q j)))

theorem independent (Q : Fin p → ProbabilityMeasure ℝ)
    (U : Fin p → Set (Fin n → ℝ)) (m : ∀ j, MeasurableSet (U j)) :
    (sample (productRow Q) n).real {x | ∀ j, (fun i => x i j) ∈ U j} =
      ∏ j, (sample (productRow Q) n).real {x | (fun i => x i j) ∈ U j} := by
  let μ := sample (productRow Q) n
  let f := fun x : Rows n p => fun j i => x i j
  have tr := transpose Q n
  have eval (j : Fin p) : MeasurePreserving (fun x : Rows n p => fun i => x i j) μ (weights (Q j) n) :=
    by
      have mp : MeasurePreserving (Function.eval j : (Fin p → Fin n → ℝ) → Fin n → ℝ)
          (Measure.pi fun j => weights (Q j) n) (weights (Q j) n) := by
        refine ⟨measurable_pi_apply j,?_⟩
        ext S hS
        rw [Measure.map_apply (measurable_pi_apply j) hS,←univ_pi_update_univ,Measure.pi_pi]
        have point (l : Fin p) : weights (Q l) n (Function.update (fun _ : Fin p => univ) j S l) =
            if l=j then weights (Q j) n S else 1 := by
          by_cases e : l=j <;> simp [e,Function.update]
        simp only [point,Finset.prod_ite_eq',Finset.mem_univ,if_true]
      exact mp.comp tr
  have e (j : Fin p) : μ.real {x | (fun i => x i j) ∈ U j} = (weights (Q j) n).real (U j) :=
    congrArg ENNReal.toReal ((eval j).measure_preimage (m j).nullMeasurableSet)
  have event : {x : Rows n p | ∀ j, (fun i => x i j) ∈ U j} = f ⁻¹' Set.univ.pi U := by
    ext x; simp only [f,Set.mem_preimage,mem_univ_pi,mem_setOf_eq]
  rw [event]
  have hx : μ.real (f ⁻¹' Set.univ.pi U) = (Measure.pi fun j => weights (Q j) n).real (Set.univ.pi U) :=
    congrArg ENNReal.toReal (tr.measure_preimage (MeasurableSet.univ_pi m).nullMeasurableSet)
  refine hx.trans ?_
  change _ = ∏ j, μ.real _
  simp_rw [e]
  simp [measureReal_def,Measure.pi_pi]

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Centered Var -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable [NeZero p]

def fittedColumn (t : ℝ) (j : Fin p) : Set (Rows n p × (Fin n → ℝ)) :=
  {z | score z.2 (fun i => z.1 i j) ≤ t}

theorem wild_factors (Q : Fin p → ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    Factors (sample (productRow Q) n) {z | passes t z.1 z.2} (fittedColumn t) := by
  refine ⟨passes_meas t,?_,?_,?_⟩
  · intro j
    unfold fittedColumn
    exact measurableSet_le (by unfold score; fun_prop) measurable_const
  · intro w
    simp only [sectionAt,mem_setOf_eq,passes_iff]
    exact independent Q (fun _ => {z | score w z ≤ t}) (fun _ => score_meas w t)
  · intro w v
    rw [show sectionAt {z : Rows n p × (Fin n → ℝ) | passes t z.1 z.2} w ∩
        sectionAt {z | passes t z.1 z.2} v =
          {x | ∀ j, score w (fun i => x i j) ≤ t ∧ score v (fun i => x i j) ≤ t} by
        ext x; simp only [mem_inter_iff,sectionAt,mem_setOf_eq,passes_iff,forall_and]]
    exact independent Q (fun _ => {z | score w z ≤ t} ∩ {z | score v z ≤ t})
      (fun _ => (score_meas w t).inter (score_meas v t))

def meanCDF (ν : ProbabilityMeasure ℝ) (n : ℕ) (P : RowLaw p) (t : ℝ) :=
  ∫ x, wildCDF ν t x ∂sample P n

/-- For independent columns this is a bound on the variance about the
actual unconditional mean. No tail hypothesis on the observations is used. -/
theorem variance (h : matching ν B) (Q : Fin p → ProbabilityMeasure ℝ)
    (n : ℕ) (tp : 0 < t) :
    (∫ x, errSq ν t (meanCDF ν n (productRow Q) t) x ∂sample (productRow Q) n) ≤
      price B t := by
  letI : IsProbabilityMeasure (sample (productRow Q) n) := Measure.pi.instIsProbabilityMeasure _
  apply factor_variance _ (weights ν n) (wild_factors Q n t)
    (by unfold price; positivity)
  intro i x
  simpa only [fittedColumn,mem_setOf_eq,not_le] using
    column_tail h tp (fun k => x k i)

theorem deviation (h : matching ν B) (Q : Fin p → ProbabilityMeasure ℝ)
    (n : ℕ) (tp : 0 < t) {d : ℝ} (dp : 0 < d) :
    (sample (productRow Q) n).real {x | d ≤ |wildCDF ν t x-meanCDF ν n (productRow Q) t|} ≤
      price B t / d^2 := by
  let P := productRow Q
  let μ := sample P n
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let m := meanCDF ν n P t
  let S := {x : Rows n p | d ≤ |wildCDF ν t x-m|}
  have meas : MeasurableSet S :=
    measurableSet_le measurable_const ((wildCDF_measurable ν t).sub_const m).abs
  have cost := variance h Q n tp
  apply (le_div_iff₀ (sq_pos_of_pos dp)).mpr
  apply le_trans _ cost
  change μ.real S * d^2 ≤ ∫ x, errSq ν t m x ∂μ
  rw [←smul_eq_mul,←setIntegral_const,←integral_indicator meas]
  apply integral_mono ((integrable_const _).indicator meas) (errSq_integrable μ ν t m)
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,errSq,←sq_abs (wildCDF ν t x-m)]
    exact pow_le_pow_left₀ dp.le hx _
  · rw [indicator_of_not_mem hx]
    exact sq_nonneg _

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Rot -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open scoped RealInnerProductSpace
abbrev vec (x : Fin n → ℝ) := (coeffs n).symm x
abbrev refl (x : vectorN n) :=
  Submodule.reflection (Submodule.span ℝ ({x} : Set (vectorN n)))ᗮ

def unit (x : vectorN n) := ‖x‖⁻¹ • x
def shift (r : ℝ) (u x : vectorN n) := x - (r * ⟪u,x⟫) • u

theorem unit_norm (x : vectorN n) (ne : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]

theorem unit_le (x : vectorN n) : ‖unit x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [unit,h]
  exact (unit_norm x h).le

theorem unit_proj (u x : vectorN n) (r : ℝ) :
    (r * ⟪unit u,x⟫) • unit u = (r * (⟪u,x⟫ / ‖u‖^2)) • u := by
  rw [unit,real_inner_smul_left,smul_smul]
  congr 1
  ring

theorem refl_shift (u x : vectorN n) : refl u x = shift 2 (unit u) x := by
  rw [shift,unit_proj,refl,Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply,neg_sub,two_smul,mul_smul,two_smul]
  rfl

theorem axis_sq (n : ℕ) : ‖axis n‖^2 = (n:ℝ) := by
  rw [norm_sq]
  have h (i : Fin n) : axis n i = 1 := rfl
  simp [h]

theorem res_shift (x : vectorN n) : Gaussian.residual x = shift 1 (unit (axis n)) x := by
  rw [shift,unit_proj,one_mul,axis_sq,real_inner_comm _ (axis n),Gaussian.residual,Gaussian.avg]

theorem res_symm (w x : vectorN n) : ⟪w,Gaussian.residual x⟫ = ⟪Gaussian.residual w,x⟫ := by
  rw [Gaussian.residual,Gaussian.residual,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    Gaussian.avg,Gaussian.avg,real_inner_comm _ (axis n)]
  ring

theorem res_sq (w : vectorN n) : ‖Gaussian.residual w‖^2 = ‖w‖^2 - (n:ℝ)*(Gaussian.avg w)^2 := by
  have same : ⟪Gaussian.residual w,Gaussian.residual w⟫ = ⟪w,Gaussian.residual w⟫ := by
    conv_lhs => lhs; rw [Gaussian.residual]
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm _ (axis n),res_axis,mul_zero,sub_zero]
  rw [←real_inner_self_eq_norm_sq,same,Gaussian.residual,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,Gaussian.avg]
  by_cases h : (n:ℝ) = 0
  · simp [h]
  field_simp
  ring

def rot (Q : vectorN n ≃ₗᵢ[ℝ] vectorN n) (x : Fin n → ℝ) := (coeffs n) (Q (vec x))
theorem rot_law (Q : vectorN n ≃ₗᵢ[ℝ] vectorN n) :
    MeasurePreserving (rot Q) (iidNormal n) (iidNormal n) := by
  have h : MeasurePreserving (coeffs n).symm (iidNormal n) (gaussianVec n) :=
    (coeffs n).symm.measurable.measurePreserving _
  exact (MeasurePreserving.symm (coeffs n).symm h).comp ((gaussianVec_rotation Q).comp h)

theorem vec_rot (Q : vectorN n ≃ₗᵢ[ℝ] vectorN n) (x) : vec (rot Q x) = Q (vec x) :=
  (coeffs n).symm_apply_apply _

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Projection -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open scoped RealInnerProductSpace
def proj (u : vectorN n) (x : Fin n → ℝ) := ⟪u,vec x⟫

theorem dot (v z : vectorN n) : ⟪v,z⟫ = ∑ i, v i*z i := by
  simp [PiLp.inner_apply,mul_comm]

theorem proj_mgf (u : vectorN n) (s : ℝ) :
    mgf (proj u) (iidNormal n) s = exp (s^2 * ‖u‖^2/2) := by
  have mg (i : Fin n) : (∫ x, exp (s*(u i*x)) ∂normalRef) =
      exp (s^2/2*(u i)^2) := by
    simp_rw [←mul_assoc]
    have m := mgf_gaussianReal (μ:=0) (v:=1) (X:=id) (p:=normalRef) (by simp [normalRef]) (s*u i)
    simp only [zero_mul,zero_add,NNReal.coe_one,one_mul,mgf,id] at m
    exact m.trans (by congr 1;ring)
  have eq (x : Fin n → ℝ) : proj u x = ∑ i, u i*x i := dot u (vec x)
  simp only [mgf,eq,Finset.mul_sum,Real.exp_sum]
  have prod := @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => ℝ)
    (fun i x => exp (s*(u i*x))) (fun _ => ⟨normalRef⟩)
    (fun _ => inferInstanceAs (SigmaFinite normalRef))
  apply prod.trans
  simp_rw [mg]
  rw [←Real.exp_sum,←Finset.mul_sum,norm_sq]; congr 1;ring

theorem proj_tail (u : vectorN n) {c d : ℝ} (cp : 0 < c)
    (cu : ‖u‖ ≤ c) (dp : 0 < d) :
    (iidNormal n).real {z | c*d < |proj u z|} ≤ 2*exp (-(d^2/2)) := by
  let μ := iidNormal n
  let a := d/c
  have ap : 0 < a := div_pos dp cp
  have i (s) : Integrable (fun z => exp (s*proj u z)) μ :=
    mgf_pos_iff.mp ((proj_mgf u s).symm ▸ exp_pos _)
  have pos := measure_ge_le_exp_mul_mgf (μ:=μ) (X:=proj u) (c*d) ap.le (i a)
  have neg := measure_le_le_exp_mul_mgf (μ:=μ) (X:=proj u) (-(c*d)) (neg_nonpos.mpr ap.le) (i (-a))
  unfold μ at pos neg
  rw [proj_mgf,←exp_add] at pos neg
  have e : -a*(c*d) + a^2*‖u‖^2/2 ≤ -(d^2/2) := by
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) cu 2) (sq_nonneg a)
    have l : -a*(c*d)+a^2*c^2/2 = -(d^2/2) := by unfold a; field_simp;ring
    linarith only [b,l]
  have lower := neg.trans (exp_le_exp.mpr
    (show -(-a)* -(c*d) + (-a)^2*‖u‖^2/2 ≤ -(d^2/2) by linarith only [e]))
  rw [two_mul]
  apply le_trans _ ((measureReal_union_le ..).trans (add_le_add (pos.trans (exp_le_exp.mpr e)) lower))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  change c*d < |proj u z| at hz
  exact (lt_abs.mp hz).imp (fun h => h.le) (fun h => by change proj u z ≤ -_; linarith)

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Quadratic -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open scoped RealInnerProductSpace
def mass (w : Fin n → ℝ) (x : vectorN n) := ∑ i, (w i*x i)^2
def weightedDir (w : Fin n → ℝ) (u : vectorN n) := vec (fun i => (w i)^2*u i)
def coef (B : ℝ) := 1+B^2

theorem quad_small (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ B)
    (u : vectorN n) (un : ‖u‖ ≤ 1) :
    mass w u ≤ coef B ∧ ‖weightedDir w u‖ ≤ coef B := by
  have hu : ∑ i, (u i)^2 ≤ 1 := by
    rw [←norm_sq]
    exact pow_le_one₀ (norm_nonneg _) un
  have e (i) : (w i)^2 ≤ coef B := by
    have v := pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
    rw [sq_abs] at v
    exact v.trans (le_add_of_nonneg_left zero_le_one)
  have cp : 0 ≤ coef B := by unfold coef; positivity
  constructor
  · apply le_trans _ (mul_le_of_le_one_right cp hu)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (e i) (sq_nonneg _)
  · apply le_of_sq_le_sq _ cp
    rw [norm_sq]
    apply le_trans _ (mul_le_of_le_one_right (sq_nonneg (coef B)) hu)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change ((w i)^2*u i)^2 ≤ _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (e i) 2) (sq_nonneg _)

theorem mass_shift (w : Fin n → ℝ) (r : ℝ) (u z : vectorN n) :
    let a := r*⟪u,z⟫
    mass w (shift r u z) - mass w z =
      a^2 * mass w u - 2*a*⟪weightedDir w u,z⟫ := by
  intro a
  rw [dot,mass,mass,mass,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (w i*(z i - a*u i))^2-(w i*z i)^2 =
    a^2*(w i*u i)^2-2*a*((w i)^2*u i*z i)
  ring

def changeSet (w : Fin n → ℝ) (B d r : ℝ) (u : vectorN n) :=
  {z : Fin n → ℝ | 8*coef B*d^2 <
    |mass w (shift r u (vec z)) - mass w (vec z)|}

theorem change_meas (w : Fin n → ℝ) (B d r : ℝ) (u : vectorN n) :
    MeasurableSet (changeSet w B d r u) := by
  have m : Measurable (vec (n:=n)) := (coeffs n).symm.measurable
  have s : Continuous (shift r u) := by unfold shift; fun_prop
  have q : Continuous (mass w) := by unfold mass; fun_prop
  exact measurableSet_lt measurable_const
    (((q.measurable.comp (s.measurable.comp m)).sub (q.measurable.comp m)).abs)

theorem change_prob (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ B)
    (u : vectorN n) (un : ‖u‖ ≤ 1) {d r : ℝ} (dp : 0 < d) (rr : |r| ≤ 2) :
    (iidNormal n).real (changeSet w B d r u) ≤ 4*exp (-(d^2/2)) := by
  have cp : 0 < coef B := by unfold coef; positivity
  obtain ⟨m,j⟩ := quad_small w hw u un
  have v := proj_tail u zero_lt_one un dp
  have z := proj_tail _ cp j dp
  rw [show 4*exp (-(d^2/2)) = 2*exp (-(d^2/2))+2*exp (-(d^2/2)) by ring]
  apply le_trans _ ((measureReal_union_le ..).trans (add_le_add v z))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x high
  by_contra bad
  simp only [mem_union,mem_setOf_eq,not_or,not_lt,one_mul,proj] at bad
  change 8*coef B*d^2 < |mass w (shift r u (vec x))-mass w (vec x)| at high
  rw [mass_shift] at high
  let a := r*⟪u,vec x⟫
  have ha : |a| ≤ 2*d := by
    rw [show a = _ from rfl,abs_mul]
    exact mul_le_mul rr bad.1 (abs_nonneg _) (by norm_num)
  have q : |a^2*mass w u| ≤ (2*d)^2*coef B := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg
      (show 0 ≤ mass w u by unfold mass; positivity),← sq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _) m
      (by unfold mass; positivity) (by positivity)
  have b : |2*a*⟪weightedDir w u,vec x⟫| ≤ 2*(2*d)*(coef B*d) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) bad.2 (abs_nonneg _) (by positivity)
  exact (not_le.mpr high) ((abs_sub ..).trans ((add_le_add q b).trans_eq (by ring)))

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Ratio Order -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

/-- Both scores are computed with their own denominators. -/
theorem ratio_order {X Y A C b : ℝ} (xp : 0 ≤ X) (yp : 0 ≤ Y) (ap : 0 < A)
    (bp : 0 ≤ b) (bu : b ≤ 1/2) (ac : |C-A| ≤ b*A)
    (l : (1-b)*(X^2*A) ≤ Y^2*C) (u : Y^2*C ≤ X^2*A) :
    Y ≤ (1+4*b)*X ∧ X ≤ (1+4*b)*Y := by
  have aux {x y : ℝ} (yn : 0 ≤ y) (h : (1-b)*(x^2*A) ≤ (1+b)*(y^2*A)) :
      x ≤ (1+4*b)*y := by
    have e : (1-b)*x^2 ≤ (1+b)*y^2 :=
      le_of_mul_le_mul_right (by linarith only [h] : (1-b)*x^2*A ≤ (1+b)*y^2*A) ap
    have pos : 0 < 1-b := by linarith
    have z : (1-b)*(1+4*b)^2 ≥ 1+b := by
      nlinarith only [bp,mul_nonneg (sq_nonneg b) (sub_nonneg.mpr bu)]
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ pos
    linarith only [mul_le_mul_of_nonneg_right z (sq_nonneg y),e]
  have c0 : (1-b)*A ≤ C := by linarith only [(abs_le.mp ac).1]
  have c1 : C ≤ (1+b)*A := by linarith only [(abs_le.mp ac).2]
  exact ⟨aux xp (by linarith only [mul_le_mul_of_nonneg_left c0 (sq_nonneg Y),mul_nonneg bp (mul_nonneg (sq_nonneg X) ap.le),u]),
    aux yp (by linarith only [mul_le_mul_of_nonneg_left c1 (sq_nonneg Y),l])⟩

theorem score_window {X Y b t : ℝ} (bp : 0 ≤ b) (tp : 0 ≤ t)
    (order : Y ≤ (1+4*b)*X ∧ X ≤ (1+4*b)*Y) :
    (X ≤ t-4*b*t → Y ≤ t) ∧ (Y ≤ t → X ≤ t+4*b*t) := by
  constructor
  · intro h
    linarith only [order.1,mul_le_mul_of_nonneg_left h (show 0 ≤ 1+4*b by positivity),
      mul_nonneg (sq_nonneg b) tp]
  · intro h
    linarith only [order.2,mul_le_mul_of_nonneg_left h (show 0 ≤ 1+4*b by positivity)]

open scoped RealInnerProductSpace

theorem align {w : vectorN n} (wp : 0 < ‖w‖^2) {b : ℝ} (bu : b ≤ 1/2)
    (lose : (n:ℝ)*(Gaussian.avg w)^2 ≤ b*‖w‖^2) :
    ∃ v : vectorN n, ∀ x : vectorN n,
      (1-b)*⟪w,x⟫^2 ≤ ⟪w,Gaussian.residual (refl v x)⟫^2 ∧
      ⟪w,Gaussian.residual (refl v x)⟫^2 ≤ ⟪w,x⟫^2 := by
  let r := Gaussian.residual w
  have low : (1-b)*‖w‖^2 ≤ ‖r‖^2 := by unfold r; rw [res_sq]; linarith
  have high : ‖r‖^2 ≤ ‖w‖^2 := by unfold r; rw [res_sq]; exact sub_le_self _ (by positivity)
  have rp := (mul_pos (by linarith : 0 < 1-b) wp).trans_le low
  have wn : w ≠ 0 := by intro e; simp [e] at wp
  have rn : r ≠ 0 := by intro e; simp [e] at rp
  let v := unit w - unit r
  have h : refl v (unit w) = unit r :=
    Submodule.reflection_sub ((unit_norm w wn).trans (unit_norm r rn).symm)
  refine ⟨v,fun x => ?_⟩
  have eq : ⟪unit r,refl v x⟫ = ⟪unit w,x⟫ := by rw [←h,(refl v).inner_map_map]
  have change (u z : vectorN n) (hu : u ≠ 0) : ⟪u,z⟫ = ‖u‖ * ⟪unit u,z⟫ := by
    rw [unit,real_inner_smul_left,←mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu),one_mul]
  rw [res_symm,change r _ rn,eq,change w _ wn,mul_pow,mul_pow,←mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right low (sq_nonneg _),mul_le_mul_of_nonneg_right high (sq_nonneg _)⟩

end SelfNormalized.WildCube.Concentration
end
end

/-! ## One Column -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open scoped RealInnerProductSpace
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
variable [NeZero n] [NeZero p]

omit [NeZero n] in
theorem identity_raw (w z : Fin n → ℝ) (pos : 0 < mass w (vec z)) :
    (ratio z w)^2 * mass w (vec z) = ⟪vec w,vec z⟫^2 := by
  rw [ratio,dot,sq_abs,div_pow]
  change ((∑ i, w i*z i)^2 / (sqrt (mass w (vec z)))^2)*mass w (vec z) = _
  rw [sq_sqrt pos.le,div_mul_cancel₀ _ pos.ne']
  rfl

omit [NeZero n] in
theorem identity_cen (w z : Fin n → ℝ) (pos : 0 < mass w (Gaussian.residual (vec z))) :
    (score w z)^2 * mass w (Gaussian.residual (vec z)) = ⟪vec w,Gaussian.residual (vec z)⟫^2 := by
  have e : score w z = ratio (coeffs n (Gaussian.residual (vec z))) w := by
    have h : coeffs n (Gaussian.residual (vec z)) =
        fun i => z i-(∑ j, z j)/(n:ℝ) := by
      ext i
      rw [Gaussian.residual,avg_sum]
      change z i - ((∑ j, z j)/(n:ℝ))*1 = _
      rw [mul_one]
    rw [h]
    rfl
  rw [e]
  have r := identity_raw w (coeffs n (Gaussian.residual (vec z)))
  rw [vec,(coeffs n).symm_apply_apply] at r
  exact r pos

def fraction (n p : ℕ) (B : ℝ) := 512*coef B*logSize n p / n
theorem fraction_pos (n p : ℕ) [NeZero n] [NeZero p] (B : ℝ) :
    0 < fraction n p B := by
  have d := zero_lt_one.trans_le (logSize_ge_one n p)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold fraction coef; positivity

theorem perturb (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ B) (v : vectorN n) (p : ℕ) [NeZero p] :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
    (iidNormal n).real E ≤ 8*exp (-3*logSize n p) ∧
    ∀ z ∉ E, (n:ℝ)/4 ≤ mass w (vec z) →
    |mass w (Gaussian.residual (refl v (vec z))) - mass w (vec z)| ≤
      fraction n p B*mass w (vec z) := by
  let D := logSize n p
  let d := sqrt (6*D)
  have dp : 0 < D := zero_lt_one.trans_le (logSize_ge_one n p)
  have dd : 0 < d := by unfold d; positivity
  have cp : 0 < coef B := by unfold coef; positivity
  have nd : d^2 = 6*D := sq_sqrt (by positivity)
  let S := changeSet w B d 2 (unit v)
  let T := changeSet w B d 1 (unit (axis n))
  let Q := refl v
  have m : MeasurableSet T := change_meas ..
  refine ⟨S ∪ (rot Q ⁻¹' T),(change_meas ..).union (m.preimage (rot_law Q).measurable),?_,?_⟩
  · have h := measureReal_union_le (μ:=iidNormal n) S (rot Q ⁻¹' T)
    rw [show (iidNormal n).real (rot Q ⁻¹' T) = (iidNormal n).real T from
      congrArg ENNReal.toReal ((rot_law Q).measure_preimage m.nullMeasurableSet)] at h
    refine (h.trans (add_le_add (change_prob w hw _ (unit_le v) dd (by norm_num))
      (change_prob w hw _ (unit_le (axis n)) dd (by norm_num)))).trans_eq ?_
    rw [nd,show -(6*D/2) = -3*logSize n p by unfold D;ring];ring
  · intro z good large
    have a : |mass w (shift 2 (unit v) (vec z)) - mass w (vec z)| ≤ 8*coef B*d^2 :=
      le_of_not_gt (fun hx => good (Or.inl hx))
    have b : |mass w (shift 1 (unit (axis n)) (vec (rot Q z))) - mass w (vec (rot Q z))| ≤
        8*coef B*d^2 := le_of_not_gt (fun hx => good (Or.inr hx))
    rw [vec_rot,←res_shift] at b
    rw [←refl_shift] at a
    apply (abs_sub_le _ (mass w (Q (vec z))) _).trans
    apply (add_le_add b a).trans
    have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    apply le_trans _ (mul_le_mul_of_nonneg_left large (fraction_pos n p B).le)
    rw [nd,fraction]
    change _ ≤ (512*coef B*D/n)*(n/4:ℝ)
    field_simp
    linarith [mul_pos cp dp]

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Aligned -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open scoped RealInnerProductSpace
open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
variable [NeZero n] [NeZero p]

def regularWeights (n p : ℕ) (B : ℝ) (w : Fin n → ℝ) :=
  (∀ i, |w i| ≤ B) ∧
  |(∑ i, w i)/(n:ℝ)| ≤ 4*scale n p ∧ (n:ℝ)/4 ≤ ∑ i, (w i)^2

theorem column_comparison (w : Fin n → ℝ) (reg : regularWeights n p B w)
    (small : fraction n p B ≤ 1/2) (tp : 0 ≤ t) :
    ∃ Q : vectorN n ≃ₗᵢ[ℝ] vectorN n, ∃ E : Set (Fin n → ℝ),
    MeasurableSet E ∧ (iidNormal n).real E ≤ 8*exp (-3*logSize n p) ∧
    ∀ z ∉ E, (n:ℝ)/4 ≤ ∑ i, (w i*z i)^2 →
    (ratio z w ≤ t-4*fraction n p B*t → score w (rot Q z) ≤ t) ∧
    (score w (rot Q z) ≤ t → ratio z w ≤ t+4*fraction n p B*t) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have wt : (n:ℝ)/4 ≤ ‖vec w‖^2 := by rw [norm_sq]; exact reg.2.2
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have fp := fraction_pos n p B
  have loss : (n:ℝ)*(Gaussian.avg (vec w))^2 ≤ fraction n p B*‖vec w‖^2 := by
    rw [avg_sum]
    have l : |(∑ i, vec w i)/n| ≤ 4*scale n p := reg.2.1
    have a := pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs,mul_pow,scale_sq] at a
    apply (mul_le_mul_of_nonneg_left a np.le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left wt fp.le)
    rw [fraction,coef]
    field_simp
    nlinarith only [dp,mul_nonneg (sq_nonneg B) dp.le]
  obtain ⟨v,h⟩ := align (lt_of_lt_of_le (by positivity) wt) small loss
  obtain ⟨E,me,pr,bound⟩ := perturb w reg.1 v p
  refine ⟨refl v,E,me,pr,?_⟩
  intro z good denom
  have ap : 0 < mass w (vec z) := lt_of_lt_of_le (by positivity : 0 < (n:ℝ)/4) denom
  have bd := bound z good denom
  have cp : 0 < mass w (Gaussian.residual (refl v (vec z))) := by
    linarith only [(abs_le.mp bd).1,mul_lt_mul_of_pos_right
      (small.trans_lt (by norm_num : (1:ℝ)/2 < 1)) ap]
  have e : (score w (rot (refl v) z))^2 * mass w (Gaussian.residual (refl v (vec z))) =
      ⟪vec w,Gaussian.residual (refl v (vec z))⟫^2 := by
    have q := identity_cen w (rot (refl v) z)
    rw [vec_rot] at q
    exact q cp
  have g := h (vec z)
  rw [← e,←identity_raw w z ap] at g
  exact score_window fp.le tp (ratio_order (abs_nonneg _) (abs_nonneg _) ap fp.le small bd g.1 g.2)

def rotateRows (p : ℕ) (Q : vectorN n ≃ₗᵢ[ℝ] vectorN n) (x : Rows n p) : Rows n p :=
  fun i j => rot Q (fun k => x k j) i

omit [NeZero n] in
theorem rotation (p : ℕ) (Q : vectorN n ≃ₗᵢ[ℝ] vectorN n) :
    MeasurePreserving (rotateRows p Q) (arrayLaw n p) (arrayLaw n p) := by
  have mp := measurePreserving_pi (fun _ : Fin p => iidNormal n) (fun _ => iidNormal n)
    (f:=fun _ => rot Q) (fun _ => rot_law Q)
  exact (sample_transpose p n).comp (mp.comp (sample_transpose n p))

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Law -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

/-- A row law obtained by a deterministic Gaussian factor. -/
structure Representation {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) : Prop where
  law : (P : Measure (Vec p)) = ProjectedSandwich.factorLaw A
  gram : ∀ i j, (∑ l, A i l*A j l) = correl P i j

variable {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ}

theorem standard_representation (p : ℕ) :
    Representation (gaussianRows p) 1 := by
  refine ⟨?_,(Replica.normal_inputs 1 p 1).2⟩
  have e : (1 : Matrix (Fin p) (Fin p) ℝ).mulVec = id := funext Matrix.one_mulVec
  rw [ProjectedSandwich.factorLaw,e,Measure.map_id]; rfl

theorem Representation.column (r : Representation P A) (s : standardRows P)
    (j : Fin p) (n : ℕ) :
    MeasurePreserving (fun x : Rows n p => fun i => x i j) (sample P n) (iidNormal n) := by
  have c : MeasurePreserving (fun x : Vec p => x j) (P : Measure (Vec p)) normalRef := by
    refine ⟨measurable_pi_apply j,?_⟩
    rw [r.law]
    exact ProjectedSandwich.factorLaw_marginal A (fun j => (r.gram j j).trans (s j).2) j
  exact measurePreserving_pi (fun _ : Fin n => (P : Measure (Vec p))) (fun _ => normalRef)
    (f:=fun _ (x : Vec p) => x j) (fun _ => c)

def transformedRows (n : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) (x : Rows n p) : Rows n p :=
  fun i => A.mulVec (x i)

theorem Representation.map (r : Representation P A) (n : ℕ) :
    MeasurePreserving (transformedRows n A) (arrayLaw n p) (sample P n) := by
  have c : MeasurePreserving A.mulVec (iidNormal p) (P : Measure (Vec p)) := by
    refine ⟨by unfold Matrix.mulVec dotProduct; fun_prop,?_⟩
    rw [r.law];rfl
  exact measurePreserving_pi (fun _ : Fin n => iidNormal p) (fun _ => (P : Measure (Vec p)))
    (f:=fun _ => A.mulVec) (fun _ => c)

theorem rotate_linear (Q : vectorN n ≃ₗᵢ[ℝ] vectorN n)
    (A : Matrix (Fin p) (Fin p) ℝ) (x : Rows n p) :
    rotateRows p Q (transformedRows n A x) = transformedRows n A (rotateRows p Q x) := by
  have sum_apply (f : Fin p → vectorN n) (i : Fin n) :
      (∑ j, f j) i = ∑ j, f j i := by
    let ev : vectorN n →+ ℝ := ⟨⟨fun v => v i,rfl⟩,fun _ _ => rfl⟩
    exact map_sum ev f Finset.univ
  ext i j
  have e : vec (fun k => transformedRows n A x k j) =
      ∑ l, A j l • vec (fun k => x k l) := by
    ext k
    rw [sum_apply]
    rfl
  change (Q (vec (fun k => transformedRows n A x k j))) i = _
  rw [e,map_sum,sum_apply]
  simp_rw [map_smul]
  rfl

theorem Representation.invariant (r : Representation P A) (Q : vectorN n ≃ₗᵢ[ℝ] vectorN n) :
    MeasurePreserving (rotateRows p Q) (sample P n) (sample P n) := by
  have a := r.map n
  have b := a.comp (rotation p Q)
  have eq : rotateRows p Q ∘ transformedRows n A = transformedRows n A ∘ rotateRows p Q :=
    funext (rotate_linear Q A)
  refine ⟨(rotation p Q).measurable,?_⟩
  calc
    _ = (arrayLaw n p).map (rotateRows p Q ∘ transformedRows n A) := by
      rw [←Measure.map_map (rotation p Q).measurable a.measurable,a.map_eq]
    _ = _ := by rw [eq]; exact b.map_eq

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Fixed Weight -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (rate logSize)
variable [NeZero n] [NeZero p]

def rawEvent (n p : ℕ) (t : ℝ) : Set (Rows n p × (Fin n → ℝ)) :=
  {z | ∀ j, ratio (fun i => z.1 i j) z.2 ≤ t}

def fitEvent (n p : ℕ) [NeZero p] (t : ℝ) : Set (Rows n p × (Fin n → ℝ)) :=
  {z | passes t z.1 z.2}

theorem raw_event_meas (n p : ℕ) (t : ℝ) : MeasurableSet (rawEvent n p t) :=
  (RowCoefficient.rectangleMeas (EmpiricalCube.cube_rectangle t)).preimage Replica.raw_meas

theorem short_meas (n p : ℕ) : MeasurableSet (short n p) := by
  unfold short
  rw [setOf_exists]
  exact MeasurableSet.iUnion (fun _ => measurableSet_lt (by fun_prop) measurable_const)

def tol (n p : ℕ) (B t : ℝ) := 4*fraction n p B*t

theorem fixed_weight {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ}
    (gLaw : Representation P A) (std : standardRows P) (w : Fin n → ℝ) (reg : regularWeights n p B w)
    (sm : fraction n p B ≤ 1/2) (tp : 0 ≤ t) :
    let μ := sample P n
    let r := fun s => μ.real (sectionAt (rawEvent n p s) w)
    let m := μ.real (sectionAt (fitEvent n p t) w)
    let loss := μ.real (sectionAt (short n p) w) + 8*(rate n p)^2
    r (t-tol n p B t) ≤ m + loss ∧ m ≤ r (t+tol n p B t) + loss := by
  intro μ r m loss
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  obtain ⟨Q,E,me,cost,h⟩ := column_comparison w reg sm tp
  let U := fun j : Fin p => {x : Rows n p | (fun i => x i j) ∈ E}
  have each (j : Fin p) : μ.real (U j) ≤ 8*exp (-3*logSize n p) := by
    have mp : MeasurePreserving (fun x : Rows n p => fun i => x i j) μ (iidNormal n) :=
      gLaw.column std j n
    exact (congrArg ENNReal.toReal (mp.measure_preimage me.nullMeasurableSet)).trans_le cost
  have eu : μ.real (⋃ j, U j) ≤ 8*(rate n p)^2 := by
    apply ((measureReal_iUnion_fintype_le U).trans
      (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j))).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [exp_cost n p]
  let bad := sectionAt (short n p) w ∪ (⋃ j, U j)
  have bl : μ.real bad ≤ loss := (measureReal_union_le ..).trans (add_le_add le_rfl eu)
  let V := rotateRows p Q ⁻¹' sectionAt (fitEvent n p t) w
  have ve : μ.real V = m := congrArg ENNReal.toReal
    ((gLaw.invariant Q).measure_preimage (section_meas (passes_meas t) w).nullMeasurableSet)
  have test (x : Rows n p) : x ∈ V ↔
      ∀ j : Fin p, score w (rot Q (fun i => x i j)) ≤ t := passes_iff t _ _
  have good (x : Rows n p) (xx : x ∉ bad) (j : Fin p) :=
    h (fun i => x i j) (fun hz => xx (Or.inr (mem_iUnion.mpr ⟨j,hz⟩)))
      (le_of_not_gt (fun low => xx (Or.inl ⟨j,low⟩)))
  have glue {F G : Set (Rows n p)} (H : ∀ x, x ∈ F → x ∉ bad → x ∈ G) :
      μ.real F ≤ μ.real G + loss := by
    apply le_trans _ ((measureReal_union_le ..).trans (add_le_add le_rfl bl))
    exact measureReal_mono fun x hx => or_iff_not_imp_right.mpr (H x hx)
  rw [←ve]
  exact ⟨glue (fun x ha ok => (test x).mpr (fun j => (good x ok j).1 (ha j))),
    glue (fun x ha ok j => (good x ok j).2 ((test x).mp ha j))⟩

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Weights -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (rate logSize square_sum_lower_tail)
variable [NeZero n] [NeZero p]

def unusual (n p : ℕ) (B : ℝ) := {w : Fin n → ℝ | ¬regularWeights n p B w}

theorem unusual_m (n p : ℕ) (B : ℝ) : MeasurableSet (unusual n p B) := by
  have s : MeasurableSet {w : Fin n → ℝ | ∀ i, |w i| ≤ B} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  exact (s.inter ((measurableSet_le (show Measurable
    (fun w : Fin n → ℝ => |(∑ i, w i)/(n:ℝ)|) by fun_prop) measurable_const).inter
    (measurableSet_le measurable_const
      (show Measurable (fun w : Fin n → ℝ => ∑ i, (w i)^2) by fun_prop)))).compl

theorem unusual_prob {M : ℝ} (mp : 0 ≤ M) (h : matching ν B)
    (sm : scale n p*B ≤ 1) (dm : 3*logSize n p*denomSize M B ≤ n) :
    (weights ν n).real (unusual n p B) ≤ 4*(rate n p)^2 := by
  have wt := transfer_weight h
  obtain ⟨x,hx⟩ := h.2.1.exists
  have bp := (abs_nonneg _).trans hx
  have m := weight_tail ν wt bp sm
  have v := support_null ν wt n
  have fi : Integrable (fun x => x^4) (ν : Measure ℝ) := by
    apply (integrable_const (B^4)).mono' (by fun_prop)
    filter_upwards [h.2.1] with z hz
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 4
  have xi : Integrable (fun x => x^2) (ν : Measure ℝ) := by
    by_contra bad
    exact zero_ne_one ((integral_undef bad).symm.trans wt.2.1)
  have f : (∫ x, x^4 ∂(ν : Measure ℝ)) ≤ (1+M)*(1+B^4) := by
    have bound : (∫ x, x^4 ∂(ν : Measure ℝ)) ≤ ∫ _x, B^4 ∂(ν : Measure ℝ) := by
      apply integral_mono_ae fi (integrable_const _)
      filter_upwards [h.2.1] with z hz
      exact (le_abs_self _).trans ((abs_pow ..).trans_le (pow_le_pow_left₀ (abs_nonneg _) hz 4))
    rw [integral_const,measureReal_univ_eq_one,one_smul] at bound
    nlinarith only [bound,mp,mul_nonneg mp (show 0 ≤ B^4 by positivity)]
  have d := square_sum_lower_tail ν n (fun x => x) measurable_id fi xi wt.2.1 f
  have e : -(n:ℝ)/denomSize M B ≤ -3*logSize n p := by
    rw [div_le_iff₀ (by unfold denomSize; positivity)]
    linarith only [dm]
  have lp : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  have b := d.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) (by norm_num : (0:ℝ) ≤ 2)).trans
    ((mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ 2*p)
      (exp_nonneg _)).trans (exp_cost n p)))
  apply le_trans _ ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add v.le m)) b) |>.trans_eq (by ring))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w bad
  by_contra hh
  rw [mem_union,mem_union,not_or,not_or] at hh
  exact bad ⟨not_not.mp hh.1.1,le_of_not_ge hh.1.2,le_of_not_gt hh.2⟩

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Sandwich -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (rate logSize)
variable [NeZero n] [NeZero p]

def rawMean (ν : ProbabilityMeasure ℝ) (P : RowLaw p) (n : ℕ) (t : ℝ) :=
  ∫ x, Replica.rawCDF ν t x ∂sample P n

/-- No measurable choice of the aligning rotation is needed. The inequalities
are proved at each fixed weight vector before integration. -/
theorem centered_sandwich {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ}
    (gLaw : Representation P A) {S M κ K b ρ : ℝ}
    (data : Data S M κ K b ρ n P) (mp : 0 ≤ M) (h : matching ν B)
    (sm : scale n p*B ≤ 1) (dm : 3*logSize n p*denomSize M B ≤ n)
    (f : fraction n p B ≤ 1/2) (tp : 0 ≤ t) :
    let m := meanCDF ν n P t
    let r := 14*(rate n p)^2
    rawMean ν P n (t-tol n p B t) ≤ m + r ∧
    m ≤ rawMean ν P n (t+tol n p B t) + r := by
  intro m r
  let μ := sample P n
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let N := weights ν n
  let I := fun (E : Set (Rows n p × (Fin n → ℝ))) w => μ.real (sectionAt E w)
  let q := I (fitEvent n p t)
  let g := fun u => I (rawEvent n p u)
  have eq : m = ∫ w, q w ∂N := (switch μ N _ (passes_meas t)).2
  have ge (s : ℝ) : rawMean ν P n s = ∫ w, g s w ∂N :=
    (switch μ N _ (raw_event_meas n p s)).2
  have qi : Integrable q N := sections_int μ N (passes_meas t)
  have gi (s) : Integrable (g s) N := sections_int μ N (raw_event_meas n p s)
  let E := unusual n p B
  let Z := fun w => (I (short n p) w + 8*(rate n p)^2) + E.indicator (fun _ => (1:ℝ)) w
  have i : Integrable (I (short n p)) N := sections_int μ N (short_meas n p)
  have ii : Integrable (fun w => I (short n p) w + 8*(rate n p)^2) N :=
    i.add (integrable_const _)
  have j := (integrable_const (μ:=N) (1:ℝ)).indicator (unusual_m n p B)
  have iz : Integrable Z N := ii.add j
  have lim : (∫ w, Z w ∂N) ≤ r := by
    have sq := denom_tail P ν (design data) (transfer_weight h)
      mp dm
    have zs : (∫ w, I (short n p) w ∂N) ≤ 2*(rate n p)^2 :=
      (switch μ N _ (short_meas n p)).2.symm.trans_le
        ((slice μ N _ (short_meas n p)).2.symm.trans_le sq)
    unfold Z
    rw [integral_add ii j,integral_add i (integrable_const _),
      integral_indicator (unusual_m n p B),setIntegral_const,smul_eq_mul,mul_one,
      integral_const,measureReal_univ_eq_one,one_smul]
    have ue : N.real E ≤ 4*(rate n p)^2 := unusual_prob mp h sm dm
    unfold r
    linarith only [zs,ue]
  have both (w) : g (t-tol n p B t) w ≤ q w + Z w ∧ q w ≤ g (t+tol n p B t) w + Z w := by
    by_cases reg : regularWeights n p B w
    · unfold Z
      rw [indicator_of_not_mem (show w ∉ E from not_not.mpr reg),add_zero]
      exact fixed_weight gLaw data.std w reg f tp
    · have big : 1 ≤ Z w := by
        unfold Z
        rw [indicator_of_mem (show w ∈ E from reg)]
        exact le_add_of_nonneg_left (add_nonneg measureReal_nonneg (by positivity))
      exact ⟨measureReal_le_one.trans (big.trans (le_add_of_nonneg_left measureReal_nonneg)),
        measureReal_le_one.trans (big.trans (le_add_of_nonneg_left measureReal_nonneg))⟩
  have glue {f k : (Fin n → ℝ) → ℝ} (fi : Integrable f N) (ki : Integrable k N)
      (bd : ∀ w, f w ≤ k w + Z w) : (∫ w, f w ∂N) ≤ (∫ w, k w ∂N) + r := by
    apply (integral_mono fi (ki.add iz) bd).trans
    simp only [Pi.add_apply]
    rw [integral_add ki iz]
    exact add_le_add le_rfl lim
  rw [eq,ge,ge]
  exact ⟨glue (gi _) qi (fun w => (both w).1),glue qi (gi _) (fun w => (both w).2)⟩

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Window -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (rate rate_squared logSize logSize_ge_one gaussianSaddleCap
  gaussian_moving_saddle_cap localGaussianSlope)
variable [NeZero n] [NeZero p]

def windowCost (B η : ℝ) := 2048*coef B*(1 + gaussianSaddleCap (η/2))
def required (M B η : ℝ) := 1+limitFactor M B η+windowCost B η

theorem constants {M : ℝ} (mp : 0 ≤ M) (B η : ℝ) :
    0 < windowCost B η ∧ 0 < required M B η ∧ limitFactor M B η ≤ required M B η ∧
    windowCost B η ≤ required M B η := by
  have w : 0 < windowCost B η := by unfold windowCost coef gaussianSaddleCap; positivity
  have a : 0 ≤ limitFactor M B η := by unfold limitFactor denomSize; positivity
  unfold required
  exact ⟨w,by positivity,by linarith,by linarith⟩

theorem bounds {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ}
    (gLaw : Representation P A) {S M κ K b ρ : ℝ}
    (data : Data S M κ K b ρ n P) (mp : 0 ≤ M) (small : required M B η * (rate n p)^2 < 1)
    (ep : 0 < η) (eu : η < 1) (_tp : 0 ≤ t)
    (cent : curve A t ∈ Icc η (1-η)) :
    fraction n p B ≤ 1/2 ∧ tol n p B t * sqrt (logSize n p) ≤
      windowCost B η * (rate n p)^2 := by
  have ct := (le_max_left t 0).trans (gaussian_moving_saddle_cap (n:=n) P
    A (design data) gLaw.gram (half_pos ep) (by linarith) (central_abs A ep cent).2)
  let A := gaussianSaddleCap (η/2)
  let L := logSize n p
  have ap : 0 ≤ A := sqrt_nonneg _
  have lp : 1 ≤ L := logSize_ge_one n p
  have ln := zero_le_one.trans lp
  have cp : 0 < coef B := by unfold coef; positivity
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have sq : fraction n p B*4 ≤ windowCost B η * (rate n p)^2 := by
    rw [fraction,rate_squared,windowCost,div_mul_eq_mul_div,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ np.le
    have e : L ≤ L^3 := by simpa using pow_le_pow_right₀ lp (show 1 ≤ 3 by decide)
    change 512*coef B*L*4 ≤ 2048*coef B*(1+A)*L^3
    linarith only [mul_le_mul_of_nonneg_left e cp.le,mul_nonneg (mul_nonneg cp.le ap)
      (pow_nonneg ln 3)]
  constructor
  · have lo := (sq.trans (mul_le_mul_of_nonneg_right (constants mp B η).2.2.2
      (sq_nonneg _))).trans small.le
    linarith
  · have sl : t*sqrt L ≤ A*L := (mul_le_mul_of_nonneg_right ct (sqrt_nonneg _)).trans_eq
      (by change A*sqrt L*sqrt L = A*L; rw [mul_assoc,mul_self_sqrt ln])
    rw [tol,mul_assoc,rate_squared]
    apply (mul_le_mul_of_nonneg_left sl (by have := fraction_pos n p B; positivity : 0 ≤
      4*fraction n p B)).trans
    rw [fraction,windowCost]
    change 4*(512*coef B*L/n)*(A*L) ≤ 2048*coef B*(1+A)*(L^3/n)
    field_simp
    apply div_le_div_of_nonneg_right _ np.le
    have e : L^2 ≤ L^3 := pow_le_pow_right₀ lp (by decide)
    nlinarith only [mul_le_mul_of_nonneg_left e (mul_nonneg cp.le ap),mul_nonneg cp.le (pow_nonneg ln 3)]

def shiftCost (K B η : ℝ) := |2*localGaussianSlope K (η/2)| * windowCost B η

theorem moved {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ}
    (gLaw : Representation P A) {S M κ K b ρ : ℝ}
    (data : Data S M κ K b ρ n P) (mp : 0 ≤ M) (kp : 0 < K) (small : required M B η * (rate n p)^2 < 1)
    (ep : 0 < η) (eu : η < 1) (tp : 0 ≤ t)
    (cent : curve A t ∈ Icc η (1-η)) {u : ℝ} (near : |u-t| ≤ tol n p B t) :
    |curve A u - curve A t| ≤ shiftCost K B η * (rate n p)^2 := by
  have bd := (bounds gLaw data mp small ep eu tp cent).2
  have s := bd.trans ((mul_le_mul_of_nonneg_right (constants mp B η).2.2.2 (sq_nonneg _)).trans small.le)
  have ub := (abs_nonneg _).trans near
  apply (absolute_slope P A (design data) gLaw.gram kp ep eu cent ub s near).trans
  rw [shiftCost,mul_assoc |2*localGaussianSlope K (η/2)|]
  exact mul_le_mul (le_abs_self _) bd (mul_nonneg ub (sqrt_nonneg _)) (abs_nonneg _)

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Bias -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (rate)
open Replica

theorem radius_nonneg [NeZero p] {A : Matrix (Fin p) (Fin p) ℝ} (ep : 0 < η) (cent : curve A t ∈ Icc η (1-η)) :
    0 ≤ t := by
  by_contra! neg
  have none : EmpiricalCube.cube (p:=p) t = ∅ := by
    ext x
    exact iff_of_false (fun h => (not_le.mpr neg) ((abs_nonneg _).trans (h (0:Fin p)))) id
  rw [curve_law,none,measureReal_empty] at cent
  exact (not_le.mpr ep) cent.1

theorem mean_unit [NeZero p] (A : Matrix (Fin p) (Fin p) ℝ) (P : RowLaw p) (ν : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    |meanCDF ν n P t-curve A t| ≤ 1 := by
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  have f : meanCDF ν n P t ≤ 1 := by
    refine (integral_mono_of_nonneg (ae_of_all _ (fun x => (wildCDF_mem ν t x).1))
      (integrable_const (1:ℝ)) (ae_of_all _ (fun x => (wildCDF_mem ν t x).2))).trans_eq ?_
    rw [integral_const,measureReal_univ_eq_one,one_smul]
  have g : 0 ≤ meanCDF ν n P t := integral_nonneg (fun x => (wildCDF_mem ν t x).1)
  have l : 0 ≤ curve A t := (curve_range A t).1
  have r : curve A t ≤ 1 := (curve_range A t).2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Signed bias of the CDF of the actual ordinary, centered wild bootstrap,
including every observation. Gaussian coordinates may be dependent. -/
theorem gaussian_bias {β M κ K b ρ : ℝ} (par : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    Representation P A → ∀ t : ℝ, curve A t ∈ Icc η (1-η) →
    |meanCDF ν n P t-curve A t| ≤ C*relaxed n p := by
  obtain ⟨C,S,cp,sp,H⟩ := before_centering par
  have ep := par.eta_pos
  have eu := par.eta_lt
  have h := par.weights
  have mp := par.moment
  have kp := par.lower.trans_le par.ordered
  obtain ⟨x,hx⟩ := h.2.1.exists
  have bp := (abs_nonneg _).trans hx
  have k := constants mp B η
  have sc : 0 ≤ shiftCost K B η := mul_nonneg (abs_nonneg _) k.1.le
  have rp := k.2.1
  refine ⟨C+4*(required M B η + shiftCost K B η + 14),S,by positivity,sp,?_⟩
  intro n p _ _ P A data rep t cent
  have r := (relaxed_pos n p).le
  have bg := budget n p
  by_cases small : required M B η * (rate n p)^2 < 1
  · obtain ⟨_,_,sm,dm,_⟩ := threshold
      ((mul_le_mul_of_nonneg_right k.2.2.1 (sq_nonneg _)).trans_lt small) bp
    have tp := radius_nonneg ep cent
    have e1 : η < 1 := by linarith
    have g := centered_sandwich rep data mp h sm dm (bounds rep data mp small ep e1 tp cent).1 tp
    have cost (u) (ne : |u-t| ≤ tol n p B t) :
        |rawMean ν P n u - curve A t| ≤ C * relaxed n p + shiftCost K B η * (rate n p)^2 := by
      have raw := (H n p P A data rep.gram u).1
      exact (abs_sub_le _ (curve A u) _).trans (add_le_add raw (moved rep data mp kp small ep e1 tp cent ne))
    have nn : 0 ≤ tol n p B t := by have := fraction_pos n p B; unfold tol; positivity
    have lo := (abs_le.mp (cost (t-tol n p B t)
      (by rw [show t-tol n p B t-t = -tol n p B t by ring,abs_neg,abs_of_nonneg nn]))).1
    have hi := (abs_le.mp (cost (t+tol n p B t) (by simp [abs_of_nonneg nn]))).2
    have big := mul_le_mul_of_nonneg_left bg (show 0 ≤ shiftCost K B η+14 by positivity)
    exact abs_le.mpr ⟨by linarith only [g.1,lo,big,mul_nonneg rp.le r],
      by linarith only [g.2,hi,big,mul_nonneg rp.le r]⟩
  · apply (mean_unit A _ _ _ _).trans
    linarith only [le_of_not_gt small,mul_le_mul_of_nonneg_left bg rp.le,
      mul_nonneg cp.le r,mul_nonneg sc r,r]

theorem normal_bias (h : matching ν B) (ep : 0 < η) (eu : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], ∀ t : ℝ,
      referenceCDF p t ∈ Icc η (1-η) →
      |meanCDF ν n (gaussianRows p) t-referenceCDF p t| ≤ C*relaxed n p := by
  have params : Parameters ν B η (1/4) 64 1 1 1 (exp (-(1/48:ℝ))) :=
    ⟨h,ep,eu,by norm_num,by norm_num,by norm_num,zero_lt_one,le_rfl,
      zero_lt_one,(exp_pos _).le,exp_lt_one_iff.mpr (by norm_num)⟩
  obtain ⟨C,S,cp,_,H⟩ := gaussian_bias params
  refine ⟨C,cp,?_⟩
  intro n p _ _
  have g := H n p _ _ (normal_inputs n p S).1 (standard_representation p)
  rwa [identity_curve] at g

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Decay -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (normalTail normalTailConstant normalTailConstant_pos
  normal_tail_lower central_gaussian_tail_budget)
open Replica

def envelope (K η : ℝ) := 2*exp (((2:ℝ)^K-1)*(-log (η/2)))/normalTailConstant

variable {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ} {S M κ K b ρ : ℝ}
theorem lower_threshold [NeZero p] (data : Data S M κ K b ρ n P)
    (fac : ∀ i j, (∑ l, A i l*A j l) = correl P i j) (kp : 0 < K) (ep : 0 < η) (cent : curve A t ∈ Icc η (1-η)) :
    log p ≤ log (envelope K η) + t^2 := by
  have tp := radius_nonneg ep cent
  have h := central_gaussian_tail_budget P A (design data) fac
    kp (half_pos ep) (central_abs A ep cent).1
  have low := normal_tail_lower tp
  have q : 1+t ≤ 2*exp (t^2/2) := by
    linarith [add_one_le_exp (t^2/2),sq_nonneg (t-1/2)]
  have c := normalTailConstant_pos
  have np : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have a := (mul_le_mul_of_nonneg_left low np.le).trans h
  rw [←mul_div_assoc, div_le_iff₀ (by linarith : (0:ℝ)<1+t)] at a
  have e := a.trans (mul_le_mul_of_nonneg_left q (exp_nonneg _))
  rw [show -t^2/2 = -(t^2/2) by ring,exp_neg,←mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)] at e
  have top : (p:ℝ) ≤ envelope K η * exp (t^2) := by
    rw [envelope,div_mul_eq_mul_div,le_div_iff₀ c,
        show exp (t^2) = exp (t^2/2)*exp (t^2/2) by rw [←exp_add];congr 1;ring]
    linarith only [e]
  have v := log_le_log np top
  rw [log_mul (by unfold envelope; positivity) (exp_pos _).ne',log_exp] at v
  exact v

def exponent (B : ℝ) := slope B/2
def decay (B : ℝ) (p : ℕ) := exp (-(exponent B*log p))
def scaleFactor (K B η : ℝ) := 3*exp (slope B*log (envelope K η))

theorem price_decay [NeZero p] (data : Data S M κ K b ρ n P)
    (fac : ∀ i j, (∑ l, A i l*A j l) = correl P i j) (kp : 0 < K) (ep : 0 < η) (cent : curve A t ∈ Icc η (1-η)) :
    price B t ≤ scaleFactor K B η * (decay B p)^2 := by
  have l := lower_threshold data fac kp ep cent
  rw [price,scaleFactor,decay,sq (exp _),mul_assoc 3,←exp_add,←exp_add,exponent]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left l (slope_pos B).le])

theorem gaussian_fluctuation (h : matching ν B) (ep : 0 < η) (n p : ℕ) [NeZero p]
    (cent : referenceCDF p t ∈ Icc η (1-η)) :
    (∫ x, errSq ν t (meanCDF ν n (gaussianRows p) t) x ∂arrayLaw n p) ≤
      scaleFactor 1 B η * (decay B p)^2 := by
  have cent1 := cent
  rw [←identity_curve] at cent1
  have data := normal_inputs n p 1
  apply le_trans _ (price_decay data.1 data.2 zero_lt_one ep cent1)
  rcases (radius_nonneg ep cent1).eq_or_lt with e|tp
  · have mu : meanCDF ν n (gaussianRows p) t ∈ Icc (0:ℝ) 1 := by
      have f : meanCDF ν n (gaussianRows p) t = ∫ x, wildCDF ν t x ∂arrayLaw n p := rfl
      rw [f]
      refine ⟨integral_nonneg fun x => (wildCDF_mem ν t x).1,?_⟩
      apply (integral_mono (cdf_first ν t).1 (integrable_const (1:ℝ))
        (fun x => (wildCDF_mem ν t x).2)).trans_eq
      simp
    apply (unit_bound (gaussianRows p) ν _ _ n mu.1 mu.2).trans
    simp [price,←e]
  · exact variance h (fun _ : Fin p => (⟨normalRef,inferInstance⟩ : ProbabilityMeasure ℝ)) n tp

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Normal Rate -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open Replica

theorem centering_identity [NeZero p] (P : RowLaw p) (n : ℕ)
    (ν : ProbabilityMeasure ℝ) (t u : ℝ) :
    (∫ x, errSq ν t u x ∂sample P n) =
    (∫ x, errSq ν t (meanCDF ν n P t) x ∂sample P n) + (meanCDF ν n P t-u)^2 := by
  let μ := sample P n
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let m := meanCDF ν n P t
  have e (x : Rows n p) : errSq ν t u x =
      errSq ν t m x + (2*(m-u))*(wildCDF ν t x-m)+(m-u)^2 := by unfold errSq;ring
  have i : Integrable (wildCDF ν t) μ := (slice μ (weights ν n) _ (passes_meas t)).1
  have l : Integrable (fun x => wildCDF ν t x - m) μ := i.sub (integrable_const _)
  have r : Integrable (fun x => errSq ν t m x + (2*(m-u))*(wildCDF ν t x-m)) μ :=
    (errSq_integrable μ ν t m).add (l.const_mul _)
  have z : (∫ x, wildCDF ν t x-m ∂μ) = 0 := by
    rw [integral_sub i (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
    exact sub_self m
  simp_rw [e]
  rw [integral_add r (integrable_const _),integral_add (errSq_integrable μ ν t m) (l.const_mul _),
    integral_const_mul,z,mul_zero,add_zero,integral_const,measureReal_univ_eq_one,one_smul]

/-- The left side concerns the exact single wild critical value. This theorem
is uniform in the nominal level. It uses neither a grid hypothesis nor an
assumption on a conditional CDF. -/
theorem gaussian_rate (h : matching ν B) (ep : 0 < η) (eu : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
      uniformError (gaussianRows p) (wildSingle (n:=n) ν .absolute) η ≤
        C * (relaxed n p + decay B p) := by
  obtain ⟨A,ap,H⟩ := normal_bias h (half_pos ep) (by linarith)
  let J := sqrt (scaleFactor 1 B (η/2))
  have k : 0 < scaleFactor 1 B (η/2) := by unfold scaleFactor;positivity
  have jp : 0 < J := sqrt_pos.mpr k
  have gp := gaussianRectangleConstant_pos
  let L := gaussianRectangleConstant + 10*(A+J)/η
  have lp : 0 < L := by unfold L; positivity
  refine ⟨1+L,by positivity,?_⟩
  intro n p _ _
  let D := decay B p
  let R := relaxed n p
  have rp : 0 < R := relaxed_pos n p
  have dp : 0 < D := exp_pos _
  by_cases hn : 2 ≤ n
  · have b : PointwiseMSE (arrayLaw n p) ν (referenceCDF p) η (A*R+J*D) := by
      intro t ht
      have g := gaussian_fluctuation h (half_pos ep) n p ht
      have u := pow_le_pow_left₀ (abs_nonneg _) (H n p t ht) 2
      rw [sq_abs] at u
      change (∫ x, errSq ν t (referenceCDF p t) x ∂sample (gaussianRows p) n) ≤ _
      rw [centering_identity]
      apply (add_le_add g u).trans
      have z : J^2 = scaleFactor 1 B (η/2) := sq_sqrt k.le
      rw [←z]
      change J^2*D^2+(A*R)^2 ≤ _
      nlinarith only [mul_nonneg (mul_nonneg ap.le rp.le) (mul_nonneg jp.le dp.le)]
    have z := gaussian_coverage_from_mse hn ep eu (show 0 < A*R+J*D by positivity) b
    have one : 1 ≤ ell p := le_add_of_nonneg_right
      (log_nonneg (by exact_mod_cast NeZero.pos p))
    have nn : 0 ≤ 1+log n := add_nonneg zero_le_one
      (log_nonneg (by exact_mod_cast NeZero.pos n))
    have er : (ell p)^2/(n:ℝ) ≤ R :=
      div_le_div_of_nonneg_right ((pow_le_pow_right₀ one (show 2 ≤ 3 by decide)).trans
        (le_add_of_nonneg_right (by positivity))) (Nat.cast_nonneg _)
    apply z.trans
    have plus : A*R+J*D ≤ (A+J)*(R+D) := by
      linarith only [mul_pos ap dp,mul_pos jp rp]
    apply (add_le_add (show gaussianRectangleConstant * (ell p)^2 / (n:ℝ) ≤
      gaussianRectangleConstant*(R+D) by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left (er.trans (le_add_of_nonneg_right dp.le)) gp.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left plus
        (by norm_num : (0:ℝ) ≤ 10)) ep.le)).trans
    change _ ≤ (1+L)*(R+D)
    have e : gaussianRectangleConstant*(R+D)+10*((A+J)*(R+D))/η = L*(R+D) := by
      unfold L;ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  · have po := NeZero.pos n
    have one : 1 ≤ R := by
      have q := relaxed_floor po (NeZero.pos p)
      rw [show n = 1 by omega, Nat.cast_one,div_one] at q
      unfold R
      rwa [show n = 1 by omega]
    apply (uniform_iff ep eu (gaussianRows p)).mpr
    intro a ha
    let E := {x : Rows n p | wildSingle ν .absolute x a}
    change |(arrayLaw n p).real E - a| ≤ _
    have lo : 0 ≤ (arrayLaw n p).real E := measureReal_nonneg
    have hi : (arrayLaw n p).real E ≤ 1 := measureReal_le_one
    exact (show |(arrayLaw n p).real E - a| ≤ 1 from abs_le.mpr
      ⟨by linarith [ha.2],by linarith [ha.1]⟩).trans
      (one.trans ((le_add_of_nonneg_right dp.le).trans
        (le_mul_of_one_le_left (add_nonneg rp.le dp.le) (le_add_of_nonneg_right lp.le))))

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Large -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

/-- A denominator-n coverage result. The lower dimension threshold makes the
conditional variance term negligible. There is no upper dimension cutoff. -/
theorem gaussian_second_order (h : matching ν B) (ep : 0 < η) (eu : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
      (n:ℝ) ^ (288*(1+B^2)^2 : ℝ) ≤ (p:ℝ) →
      uniformError (gaussianRows p) (wildSingle (n:=n) ν .absolute) η ≤
      C * relaxed n p := by
  obtain ⟨C,cp,H⟩ := gaussian_rate h ep eu
  refine ⟨2*C,by positivity,?_⟩
  intro n p _ _ dim
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have l := log_le_log (by positivity) dim
  rw [log_rpow np] at l
  have small : decay B p ≤ 1/(n:ℝ) := by
    rw [decay,one_div,← exp_log np,←exp_neg]
    apply exp_le_exp.mpr
    apply neg_le_neg
    apply le_trans _ (mul_le_mul_of_nonneg_left l (half_pos (slope_pos B)).le)
    unfold slope
    exact le_of_eq (by field_simp; ring)
  have b := small.trans (relaxed_floor (NeZero.pos n) (NeZero.pos p))
  apply (H n p).trans
  linarith only [mul_le_mul_of_nonneg_left b cp.le]

theorem large_log {γ : ℝ} (gp : 0 < γ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A*log (n:ℝ) ≤ log (gaussianDimension γ n : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have little := (isLittleO_log_rpow_atTop gp).const_mul_left A
  filter_upwards [ht.eventually little.eventuallyLE,eventually_ge_atTop 1] with n b hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  change ‖A*log n‖ ≤ ‖(n:ℝ)^γ‖ at b
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)] at b
  have g := log_le_log (exp_pos ((n:ℝ)^γ)) (Nat.le_ceil (exp ((n:ℝ)^γ)))
  rw [log_exp] at g
  exact (le_abs_self _).trans (b.trans g)

theorem along_exponential (h : matching ν B) (ep : 0 < η) (eu : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ →
    ∀ᶠ n : ℕ in atTop,
      let p := gaussianDimension γ n
      letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
      uniformError (gaussianRows p) (wildSingle (n:=n) ν .absolute) η ≤ C * relaxed n p := by
  obtain ⟨C,cp,H⟩ := gaussian_second_order h ep eu
  refine ⟨C,cp,?_⟩
  intro γ gp
  filter_upwards [large_log gp (288*(1+B^2)^2),eventually_ge_atTop 1] with n l hn
  let p := gaussianDimension γ n
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  apply H n p
  rw [← Real.log_le_log_iff (by positivity) pp,Real.log_rpow np]
  exact l

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Swap -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {Z : Type*} [MeasurableSpace Z]

abbrev vecLaw (Q : Measure Z) (p : ℕ) := Measure.pi (fun _ : Fin p => Q)

def mix (s : Finset (Fin p)) (z : (Fin p → Z) × (Fin p → Z)) (j : Fin p) :=
  if j ∈ s then z.2 j else z.1 j

theorem mix_m (s : Finset (Fin p)) : Measurable (mix (Z:=Z) s) := by
  apply measurable_pi_lambda
  intro j
  by_cases a : j ∈ s <;> simp only [mix,a,if_true,if_false] <;> fun_prop

def exchange (j : Fin p) (z : (Fin p → Z) × (Fin p → Z)) :=
  (mix {j} z,mix {j} z.swap)

theorem exchange_law (Q : Measure Z) [IsProbabilityMeasure Q] (j : Fin p) :
    MeasurePreserving (exchange j) ((vecLaw Q p).prod (vecLaw Q p))
      ((vecLaw Q p).prod (vecLaw Q p)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin p)
  have law : MeasurePreserving e (vecLaw (Q.prod Q) p) ((vecLaw Q p).prod (vecLaw Q p)) :=
    measurePreserving_arrowProdEquivProdArrow Z Z (Fin p) (fun _ => Q) (fun _ => Q)
  let f := fun (k : Fin p) => if k = j then (Prod.swap : Z × Z → Z × Z) else id
  have h (k : Fin p) : MeasurePreserving (f k) (Q.prod Q) (Q.prod Q) := by
    unfold f
    split
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have b := law.comp ((measurePreserving_pi _ _ (f:=f) h).comp (MeasurePreserving.symm e law))
  have eq : exchange (Z:=Z) j = e ∘ ((fun x i => f i (x i)) ∘ e.symm) := by
    ext z i
    · change mix {j} z i = (f i (z.1 i, z.2 i)).1
      by_cases g : i=j <;> simp [mix,f,g]
    · change mix {j} z.swap i = (f i (z.1 i, z.2 i)).2
      by_cases g : i=j <;> simp [mix,f,g]
  rw [eq]; exact b

omit [MeasurableSpace Z] in
theorem exchange_mix (s : Finset (Fin p)) (i : Fin p) (hi : i ∉ s)
    (z : (Fin p → Z) × (Fin p → Z)) :
    mix s (exchange i z) = mix (insert i s) z := by
  ext j
  by_cases h : j = i
  · subst j; simp [mix,exchange,hi]
  simp [exchange,mix,h]

theorem good_int {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {f : Y → ℝ} (m : Measurable f) (h : ∀ y, f y ∈ Icc (0:ℝ) 1) :
    Integrable f μ := by
  apply (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (h y).1]
  exact (h y).2

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Influence -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {Z : Type*} [MeasurableSpace Z]
structure Control (f : (Fin p → Z) → ℝ) (g : Fin p → (Fin p → Z) → ℝ)
    (u R : ℝ) : Prop where
  fm : Measurable f
  fr : ∀ x, f x ∈ Icc (0:ℝ) 1
  gm : ∀ i, Measurable (g i)
  gr : ∀ i x, g i x ∈ Icc (0:ℝ) 1
  err : ∀ i x, g i x - f x ∈ Icc (0:ℝ) u
  total : ∀ x, ∑ i, (g i x - f x) ≤ R
  skip : ∀ i x y, (∀ j, j ≠ i → x j = y j) → g i x = g i y

variable (Q : Measure Z) [IsProbabilityMeasure Q]
    {f : (Fin p → Z) → ℝ} {g : Fin p → (Fin p → Z) → ℝ} {u R : ℝ}

abbrev pairs (Q : Measure Z) (p : ℕ) := (vecLaw Q p).prod (vecLaw Q p)

def potential (Q : Measure Z) (a f : (Fin p → Z) → ℝ) (s : Finset (Fin p)) :=
  ∫ z, a z.1 * f (mix s z) ∂pairs Q p

theorem control_swap (h : Control f g u R) (s : Finset (Fin p)) (i : Fin p)
    (hi : i ∉ s) :
    potential Q (g i) f (insert i s) = potential Q (g i) f s := by
  let F := fun z : (Fin p → Z) × (Fin p → Z) => g i z.1 * f (mix s z)
  have fm : Measurable F := ((h.gm i).comp measurable_fst).mul (h.fm.comp (mix_m s))
  have eq (z) : F (exchange i z) = g i z.1 * f (mix (insert i s) z) := by
    unfold F
    rw [exchange_mix s i hi, h.skip i (exchange i z).1 z.1 (by
      intro j hj; simp [exchange,mix,hj])]
  unfold potential
  simp_rw [←eq]
  rw [← integral_map (exchange_law Q i).measurable.aemeasurable fm.aestronglyMeasurable,
    (exchange_law Q i).map_eq]

theorem prod_int {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {a b : X → ℝ} (am : Measurable a) (bm : Measurable b)
    (ac : ∀ x, a x ∈ Icc (0:ℝ) 1) (bc : ∀ x, b x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => a x*b x) μ := by
  apply good_int μ (am.mul bm)
  intro x
  exact ⟨mul_nonneg (ac x).1 (bc x).1, mul_le_one₀ (ac x).2 (bc x).1 (bc x).2⟩

theorem control_step (h : Control f g u R) (s : Finset (Fin p)) (i : Fin p)
    (hi : i ∉ s) :
    potential Q f f s - potential Q f f (insert i s) ≤
    u * (∫ z, g i z.1 - f z.1 ∂pairs Q p) := by
  let μ := pairs Q p
  let S := insert i s
  have fi (v) := prod_int μ (h.fm.comp measurable_fst) (h.fm.comp (mix_m v))
    (fun z => h.fr z.1) (fun z => h.fr (mix v z))
  have gi (v) := prod_int μ ((h.gm i).comp measurable_fst) (h.fm.comp (mix_m v))
    (fun z => h.gr i z.1) (fun z => h.fr (mix v z))
  have di := (good_int μ ((h.gm i).comp measurable_fst) (fun z => h.gr i z.1)).sub
    (good_int μ (h.fm.comp measurable_fst) (fun z => h.fr z.1))
  have cmp : (∫ z, (f z.1*f (mix s z)-f z.1*f (mix S z)) +
          (g i z.1*f (mix S z)-g i z.1*f (mix s z)) ∂μ) ≤
      ∫ z, u*(g i z.1-f z.1) ∂μ := by
    apply integral_mono (((fi s).sub (fi S)).add ((gi S).sub (gi s))) (di.const_mul u)
    intro z
    have e : g i (mix s z) = g i (mix S z) :=
      h.skip i _ _ (fun j hj => by simp [S,mix,hj])
    have a : f (mix S z) - f (mix s z) ≤ u := by
      linarith only [(h.err i (mix S z)).1,(h.err i (mix s z)).2,e]
    exact le_trans (le_of_eq (by dsimp;ring)) (mul_le_mul_of_nonneg_right a (h.err i z.1).1)
  erw [integral_add ((fi s).sub (fi S)) ((gi S).sub (gi s)),
    integral_sub (fi s) (fi S), integral_sub (gi S) (gi s), integral_const_mul] at cmp
  change potential Q f f s - potential Q f f S +
      (potential Q (g i) f S - potential Q (g i) f s) ≤ _ at cmp
  rw [show S = insert i s from rfl,control_swap Q h s i hi,sub_self,add_zero] at cmp
  exact cmp

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Tensor -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) [IsProbabilityMeasure Q]
    {f : (Fin p → Z) → ℝ} {g : Fin p → (Fin p → Z) → ℝ} {u R : ℝ}

theorem control_variance (h : Control f g u R) (up : 0 ≤ u) :
    (∫ x, (f x - (∫ y, f y ∂vecLaw Q p))^2 ∂vecLaw Q p) ≤ u*R := by
  let μ := vecLaw Q p
  let m := ∫ y, f y ∂μ
  let a := fun (i : Fin p) => ∫ z, g i z.1 - f z.1 ∂pairs Q p
  have telescope (s : Finset (Fin p)) :
      potential Q f f ∅ - potential Q f f s ≤ u * ∑ i ∈ s, a i := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,mul_add]
      have step : potential Q f f s - potential Q f f (insert i s) ≤ u*a i :=
        control_step Q h s i hi
      linarith only [step,ih]
  have bound : (∑ i, a i) ≤ R := by
    have di (i) : Integrable (fun z => g i z.1 - f z.1) (pairs Q p) :=
      (good_int _ ((h.gm i).comp measurable_fst) (fun z => h.gr i z.1)).sub
      (good_int _ (h.fm.comp measurable_fst) (fun z => h.fr z.1))
    unfold a
    rw [←integral_finset_sum _ (fun i _ => di i)]
    exact (integral_mono (integrable_finset_sum _ (fun i _ => di i))
      (integrable_const R) (fun z => h.total z.1)).trans_eq (by
      rw [integral_const,measureReal_univ_eq_one,one_smul])
  have bd := (telescope Finset.univ).trans (mul_le_mul_of_nonneg_left bound up)
  have start : potential Q f f ∅ = ∫ x, f x * f x ∂μ := by
    have e (z : (Fin p → Z) × (Fin p → Z)) : mix ∅ z = z.1 := by ext; simp [mix]
    unfold potential pairs
    simp_rw [e]
    rw [integral_fun_fst (fun x => f x*f x),measureReal_univ_eq_one,one_smul]
  have finish : potential Q f f Finset.univ = m*m := by
    have e (z : (Fin p → Z) × (Fin p → Z)) : mix Finset.univ z = z.2 := by ext; simp [mix]
    unfold potential pairs
    simp_rw [e]
    exact integral_prod_mul f f
  rw [start,finish] at bd
  have im := good_int μ h.fm h.fr
  have ji := prod_int μ h.fm h.fm h.fr h.fr
  have eq (x) : (f x - m)^2 = f x*f x - (2*m)*f x + m^2 := by ring
  change (∫ x, (f x-m)^2 ∂μ) ≤ _
  simp_rw [eq]
  have ii : Integrable (fun x => f x*f x-(2*m)*f x) μ := ji.sub (im.const_mul _)
  rw [integral_add ii (integrable_const _),integral_sub ji (im.const_mul _),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  change (∫ x, f x*f x ∂μ) - (2*m)*m + m^2 ≤ _
  linarith only [bd]

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Drop -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

/-- Row and column support bounds for a Gaussian factor, allowing overlap. -/
structure Load (A : Matrix (Fin p) (Fin p) ℝ) (r d : ℝ) : Prop where
  rn : 0 ≤ r
  dn : 0 ≤ d
  row : ∀ j, ∑ i, (if A j i = 0 then (0:ℝ) else 1) ≤ r
  col : ∀ i, ∑ j, (if A j i = 0 then (0:ℝ) else 1) ≤ d

variable [NeZero p] {A : Matrix (Fin p) (Fin p) ℝ} {r d : ℝ}
def avoid (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (i : Fin p)
    (x : Rows n p) : Set (Fin n → ℝ) :=
  {w | ∀ j, A j i = 0 → score w (fun k => x k j) ≤ t}

def accepted (x : Rows n p) (t : ℝ) : Set (Fin n → ℝ) := {w | passes t x w}

def skipCDF (A : Matrix (Fin p) (Fin p) ℝ) (ν : ProbabilityMeasure ℝ) (t : ℝ)
    (i : Fin p) (x : Rows n p) := (weights ν n).real (avoid A t i x)

omit [NeZero p] in
theorem avoid_m (A : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (t : ℝ) :
    MeasurableSet {z : Rows n p × (Fin n → ℝ) | z.2 ∈ avoid A t i z.1} := by
  unfold avoid
  simp only [mem_setOf_eq]
  simp only [setOf_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_le (by unfold score;fun_prop) measurable_const

omit [NeZero p] in
theorem skip_m (A : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (t : ℝ)
    (ν : ProbabilityMeasure ℝ) :
    Measurable (skipCDF (n:=n) A ν t i) :=
  (measurable_measure_prodMk_left (ν:=weights ν n) (avoid_m A i t)).ennreal_toReal

theorem accepted_meas (x : Rows n p) (t : ℝ) : MeasurableSet (accepted x t) := by
  simp only [accepted,passes_iff,setOf_forall]
  exact MeasurableSet.iInter (fun j => measurableSet_le (by unfold score;fun_prop) measurable_const)

theorem accepted_prob (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) :
    wildCDF ν t x = (weights ν n).real (accepted x t) := by
  unfold wildCDF wild Measure.real weights accepted passes
  rfl

theorem skip_eq (A : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (t : ℝ)
    (ν : ProbabilityMeasure ℝ) (x : Rows n p) :
    skipCDF A ν t i x - wildCDF ν t x =
    (weights ν n).real (avoid A t i x \ accepted x t) := by
  have sub : accepted x t ⊆ avoid A t i x :=
    fun w hw j _ => (passes_iff t x w).mp hw j
  rw [measureReal_diff sub (accepted_meas x t),accepted_prob]
  rfl

theorem skip_bound (h : matching ν B) (load : Load A r d)
    (i : Fin p) (tp : 0 ≤ t) (x : Rows n p) :
    skipCDF A ν t i x - wildCDF ν t x ∈ Icc (0:ℝ) (d*price B t) := by
  rw [skip_eq]
  refine ⟨measureReal_nonneg,?_⟩
  let U := fun j : Fin p => {w | A j i ≠ 0 ∧ t < score w (fun k => x k j)}
  have sub : avoid A t i x \ accepted x t ⊆ ⋃ j, U j := by
    rintro w ⟨hw,fail⟩
    have no : ¬∀ j, score w (fun k => x k j) ≤ t := mt (passes_iff t x w).mpr fail
    obtain ⟨j,hj⟩ := not_forall.mp no
    exact mem_iUnion.mpr ⟨j,fun e => hj (hw j e),lt_of_not_ge hj⟩
  apply ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (load.col i) (by unfold price;positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  by_cases e : A j i = 0
  · simp [U,e]
  simp only [U,e,ne_eq,not_false_eq_true,true_and,if_false,one_mul]
  rcases tp.eq_or_lt with eq|lt
  · subst t
    exact measureReal_le_one.trans (by norm_num [price])
  exact column_tail h lt (fun k => x k j)

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Total -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable [NeZero p] {A : Matrix (Fin p) (Fin p) ℝ} {r d : ℝ}

theorem skip_total (load : Load A r d) (ν : ProbabilityMeasure ℝ)
    (t : ℝ) (x : Rows n p) :
    ∑ i, (skipCDF A ν t i x - wildCDF ν t x) ≤ r := by
  let μ := weights ν n
  let E := fun i => avoid A t i x \ accepted x t
  let F := fun i => (E i).indicator (fun _ => (1:ℝ))
  have me (i) : MeasurableSet (E i) :=
by
    apply MeasurableSet.diff _ (accepted_meas x t)
    simp only [avoid,setOf_forall]
    exact MeasurableSet.iInter (fun j => MeasurableSet.iInter
      (fun _ => measurableSet_le (by unfold score;fun_prop) measurable_const))
  have fi (i) : Integrable (F i) μ := (integrable_const _).indicator (me i)
  have price (i) : skipCDF A ν t i x - wildCDF ν t x = ∫ w, F i w ∂μ := by
    rw [skip_eq]
    unfold F
    rw [integral_indicator (me i),setIntegral_const,smul_eq_mul,mul_one]
  have tot (w) : ∑ i, F i w ≤ r := by
    by_cases ok : w ∈ accepted x t
    · have zero (i) : F i w = 0 := indicator_of_not_mem (fun hw => hw.2 ok) _
      simp_rw [zero,Finset.sum_const_zero]
      exact load.rn
    have no : ¬∀ j, score w (fun k => x k j) ≤ t := mt (passes_iff t x w).mpr ok
    obtain ⟨j,hj⟩ := not_forall.mp no
    apply le_trans _ (load.row j)
    apply Finset.sum_le_sum
    intro i _
    by_cases e : A j i = 0
    · have out : w ∉ E i := fun hw => hj (hw.1 j e)
      simp [F,e,out]
    simp only [e,if_false]
    by_cases hw : w ∈ E i <;> simp [F,hw]
  simp_rw [price]
  rw [←integral_finset_sum _ (fun i _ => fi i)]
  exact (integral_mono (integrable_finset_sum _ (fun i _ => fi i))
    (integrable_const r) tot).trans_eq (by
    rw [integral_const,measureReal_univ_eq_one,one_smul])

def observed (A : Matrix (Fin p) (Fin p) ℝ) (z : Fin p → Fin n → ℝ) : Rows n p :=
  transformedRows n A (fun i j => z j i)

omit [NeZero p] in
theorem observed_skip (A : Matrix (Fin p) (Fin p) ℝ) (ν : ProbabilityMeasure ℝ)
    (t : ℝ) (i : Fin p) (z y : Fin p → Fin n → ℝ)
    (h : ∀ j, j ≠ i → z j = y j) :
    skipCDF A ν t i (observed A z) = skipCDF A ν t i (observed A y) := by
  have eq (j : Fin p) (e : A j i = 0) :
      (fun k => observed A z k j) = (fun k => observed A y k j) := by
    ext k
    unfold observed transformedRows Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro l _
    by_cases g : l = i
    · simp [g,e]
    simp only [h l g]
  unfold skipCDF
  congr 1
  ext w
  simp only [avoid, mem_setOf_eq]
  exact ⟨fun a j e => (eq j e) ▸ a j e,fun a j e => (eq j e).symm ▸ a j e⟩

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Overlap -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable [NeZero p] {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ} {r d : ℝ}

/-- Distribution-free variance bound with overlapping sets of influences.
An independent latent column can have arbitrary dependence across its n entries. -/
theorem overlap_variance (law : Measure (Fin n → ℝ)) [IsProbabilityMeasure law]
    (push : MeasurePreserving (observed A) (vecLaw law p) (sample P n))
    (h : matching ν B) (load : Load A r d) (tp : 0 ≤ t) :
    (∫ x, errSq ν t (meanCDF ν n P t) x ∂sample P n) ≤ d*price B t*r := by
  let f := wildCDF ν t ∘ (observed (n:=n) A)
  let g := fun i => skipCDF A ν t i ∘ (observed (n:=n) A)
  have ctrl : Control f g (d*price B t) r := by
    refine ⟨(wildCDF_measurable ν t).comp push.measurable,fun _ => wildCDF_mem ν t _,
      fun i => (skip_m A i t ν).comp push.measurable,
      fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩,fun i z => skip_bound h load i tp _,
      fun z => skip_total load ν t _,fun i z y a => observed_skip A ν t i z y a⟩
  have pos : 0 ≤ d*price B t := mul_nonneg load.dn (by unfold price;positivity)
  have mean : meanCDF ν n P t = ∫ y, f y ∂vecLaw law p := by
    rw [meanCDF,←push.map_eq,integral_map push.measurable.aemeasurable
      (wildCDF_measurable ν t).aestronglyMeasurable]
    rfl
  have em : Measurable (errSq (n:=n) (p:=p) ν t (meanCDF ν n P t)) :=
    ((wildCDF_measurable ν t).sub_const _).pow_const 2
  rw [←push.map_eq,integral_map push.measurable.aemeasurable em.aestronglyMeasurable,mean]
  exact control_variance law ctrl pos

theorem gaussian_variance (n : ℕ) (gauss : Representation P A) (h : matching ν B)
    (load : Load A r d) (tp : 0 ≤ t) :
    (∫ x, errSq ν t (meanCDF ν n P t) x ∂sample P n) ≤ d*price B t*r :=
  overlap_variance (iidNormal n) ((gauss.map n).comp (sample_transpose p n)) h load tp

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Buffered -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open EmpiricalCube
variable [NeZero p] {P : RowLaw p}

def away (ν : ProbabilityMeasure ℝ) (n : ℕ) (P : RowLaw p) (t e : ℝ) :=
  {x : Rows n p | e ≤ |wildCDF ν t x-meanCDF ν n P t|}

theorem away_bound (ν : ProbabilityMeasure ℝ) (n : ℕ) (P : RowLaw p)
    (t : ℝ) {e c : ℝ} (ep : 0 < e)
    (v : (∫ x, errSq ν t (meanCDF ν n P t) x ∂sample P n) ≤ c*e^3) :
    (sample P n).real (away ν n P t e) ≤ c*e := by
  let μ := sample P n
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let m := meanCDF ν n P t
  let S := away ν n P t e
  have meas : MeasurableSet S :=
    measurableSet_le measurable_const ((wildCDF_measurable ν t).sub_const m).abs
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ep)
  rw [show c*e*e^2 = c*e^3 by ring]
  apply le_trans _ v
  change μ.real S * e^2 ≤ ∫ x, errSq ν t m x ∂μ
  rw [←smul_eq_mul,←setIntegral_const,←integral_indicator meas]
  apply integral_mono ((integrable_const _).indicator meas) (errSq_integrable μ ν t m)
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,errSq,←sq_abs (wildCDF ν t x-m)]
    exact pow_le_pow_left₀ ep.le hx _
  · rw [indicator_of_not_mem hx]
    exact sq_nonneg _

/-- Place the bracket using the signed means. Only the centered errors
are charged at the two endpoints. No independence of the statistic and
the random cutoff is required. -/
theorem shifted_bracket {a l r e b v k : ℝ}
    (ml : meanCDF ν n P l ≤ a-e) (mr : a+e ≤ meanCDF ν n P r)
    (pl : a + k - rectangleMass P n (cube l) ≤ b)
    (pr : rectangleMass P n (cube r) - (a+k) ≤ b)
    (vl : (sample P n).real (away ν n P l e) ≤ v)
    (vr : (sample P n).real (away ν n P r e) ≤ v) :
    |signedError ν n P a - k| ≤ b + 2*v := by
  let μ := sample P n
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let bad := away ν n P l e ∪ away ν n P r e
  let A := {x : Rows n p | wildSingle ν .absolute x a}
  let B := fun t : ℝ => {x : Rows n p | maximum .absolute x ≤ t}
  have mb : μ.real bad ≤ v+v := (measureReal_union_le ..).trans (add_le_add vl vr)
  have bc (x : Rows n p) (ok : x ∉ bad) : l ≤ fitted ν a x ∧ fitted ν a x ≤ r := by
    have L : |wildCDF ν l x - meanCDF ν n P l| < e := lt_of_not_ge (fun h => ok (Or.inl h))
    have R : |wildCDF ν r x - meanCDF ν n P r| < e := lt_of_not_ge (fun h => ok (Or.inr h))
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

theorem buffered {a l r e b v : ℝ}
    (ml : meanCDF ν n P l ≤ a-e) (mr : a+e ≤ meanCDF ν n P r)
    (pl : a - rectangleMass P n (cube l) ≤ b)
    (pr : rectangleMass P n (cube r) - a ≤ b)
    (vl : (sample P n).real (away ν n P l e) ≤ v)
    (vr : (sample P n).real (away ν n P r e) ≤ v) :
    |signedError ν n P a| ≤ b + 2*v := by
  simpa only [sub_zero] using shifted_bracket (k:=0) ml mr
    (by simpa only [add_zero] using pl) (by simpa only [add_zero] using pr) vl vr

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Dependent -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open EmpiricalCube Replica
variable {β M κ K b ρ : ℝ}

theorem centered_transfer [NeZero p] (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {C J L e : ℝ} (ep : 0 < η) (eu : η < 1/2)
    (cp : 0 < C) (jp : 0 < J) (lp : 0 < L) (epos : 0 < e)
    (std : standardRows P) (fac : ∀ i j, (∑ l, A i l*A j l) = correl P i j)
    (G : ∀ t, |rectangleMass P n (cube t) - curve A t| ≤ C*e)
    (mean : ∀ t, curve A t ∈ Icc (η/2) (1-η/2) →
      |meanCDF ν n P t - curve A t| ≤ J*e)
    (V : ∀ t, curve A t ∈ Icc (η/2) (1-η/2) →
      (∫ x, errSq ν t (meanCDF ν n P t) x ∂sample P n) ≤ L*e^3) :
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
    have fl : curve A l = a-δ := reference_level P A std fac hp il
    have fu : curve A u = a+δ := reference_level P A std fac hp iu
    have cl : curve A l ∈ Icc (η/2) (1-η/2) := fl.symm ▸ il
    have cu : curve A u ∈ Icc (η/2) (1-η/2) := fu.symm ▸ iu
    have ml := (abs_le.mp (mean l cl)).2
    have mu := (abs_le.mp (mean u cu)).1
    rw [fl] at ml
    rw [fu] at mu
    have low : meanCDF ν n P l ≤ a-e := by
      unfold δ at ml;linarith only [ml]
    have high : a+e ≤ meanCDF ν n P u := by
      unfold δ at mu;linarith only [mu]
    have gl := (abs_le.mp (G l)).1
    have gu := (abs_le.mp (G u)).2
    rw [fl] at gl
    rw [fu] at gu
    have v (t : ℝ) (ct : curve A t ∈ Icc (η/2) (1-η/2)) :
        (sample P n).real (away ν n P t e) ≤ L*e := by
      apply away_bound ν n P t epos
      exact V t ct
    apply (buffered (b:=C*e+δ) low high (by linarith only [gl]) (by linarith only [gu])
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

/-- A uniform bound for dependent Gaussian coordinates. The error parameter
can be chosen as the larger of R and the cube root of r d p^(-slope B).
Neither the support bounds nor the dimension enter the constants. -/
theorem dependent_rate (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (r d e : ℝ),
      Data S M κ K b ρ n P → Representation P A → Load A r d →
      relaxed n p ≤ e → r*d*(decay B p)^2 ≤ e^3 →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*e := by
  have ep := h.eta_pos
  have hp := half_pos ep
  have kp := h.lower.trans_le h.ordered
  have h' : Parameters ν B (η/2) β M κ K b ρ :=
    ⟨h.weights,hp,by linarith [h.eta_lt],h.beta_pos,h.beta_lt,h.moment,h.lower,
      h.ordered,h.freq_pos,h.gap_lo,h.gap_hi⟩
  obtain ⟨C,S,cp,sp,pop⟩ := deterministic_cube h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨J,T,jp,_,bias⟩ := gaussian_bias h'
  let L := scaleFactor K B (η/2)
  have lp : 0 < L := by unfold L scaleFactor; positivity
  let W := C + (J+1) + 2*L
  have wp : 0 < W := by unfold W; positivity
  refine ⟨W + 2*(J+1)/η,max S T,by positivity,lt_of_lt_of_le sp (le_max_left ..),?_⟩
  intro n p _ _ P A r d e data gauss load re dim
  have epos := (relaxed_pos n p).trans_le re
  apply centered_transfer P A ep h.eta_lt cp jp lp epos data.std gauss.gram
  · intro t
    exact (pop n p P A (data.restrict (le_max_left ..)) gauss.gram t).trans
      (mul_le_mul_of_nonneg_left re cp.le)
  · intro t ct
    exact (bias n p P A (data.restrict (le_max_right ..)) gauss t ct).trans
      (mul_le_mul_of_nonneg_left re jp.le)
  · intro t ct
    apply (gaussian_variance n gauss h.weights load (radius_nonneg hp ct)).trans
    have z : price B t ≤ L*(decay B p)^2 := price_decay data gauss.gram kp hp ct
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z load.dn) load.rn).trans
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left dim lp.le)

theorem dependent_second_order (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (r d : ℝ),
      Data S M κ K b ρ n P → Representation P A → Load A r d →
      r*d*(decay B p)^2 ≤ (relaxed n p)^3 →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*relaxed n p := by
  obtain ⟨C,S,cp,sp,H⟩ := dependent_rate h
  exact ⟨C,S,cp,sp,fun n p _ _ P A r d data g load e =>
    H n p P A r d _ data g load le_rfl e⟩

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Polynomial -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open EmpiricalCube Replica
variable {β M κ K b ρ : ℝ}

/-- The first alternative permits independent coordinates with different
marginal distributions. The second permits overlapping linear factors.
The observed data need not have a Gaussian distribution in either case. -/
def Design (n : ℕ) (P : RowLaw p) (r d : ℝ) : Prop :=
  (r = 1 ∧ d = 1 ∧ ∃ Q : Fin p → ProbabilityMeasure ℝ, P = productRow Q) ∨
  ∃ (U : Matrix (Fin p) (Fin p) ℝ) (law : ProbabilityMeasure (Fin n → ℝ)),
    Load U r d ∧ MeasurePreserving (observed U) (vecLaw (law : Measure _) p) (sample P n)

theorem design_variance [NeZero p] {P : RowLaw p} {r d : ℝ}
    (h : matching ν B) (gen : Design n P r d) (tp : 0 ≤ t) :
    (∫ x, errSq ν t (meanCDF ν n P t) x ∂sample P n) ≤ (r*d)*price B t := by
  rcases gen with ⟨rfl,rfl,Q,rfl⟩|⟨U,law,load,push⟩
  · rw [one_mul,one_mul]
    rcases tp.eq_or_lt with eq|lt
    · let P := productRow Q
      letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
      have m : meanCDF ν n P t ∈ Icc (0:ℝ) 1 := by
        refine ⟨integral_nonneg fun x => (wildCDF_mem ν t x).1,?_⟩
        apply (integral_mono (good_int (sample P n) (wildCDF_measurable ν t) (wildCDF_mem ν t))
          (integrable_const (1:ℝ)) (fun x => (wildCDF_mem ν t x).2)).trans_eq
        rw [integral_const,measureReal_univ_eq_one,one_smul]
      apply (unit_bound P ν _ _ n m.1 m.2).trans
      norm_num [price,←eq]
    exact variance h Q n lt
  apply (overlap_variance (law : Measure _) push h load tp).trans_eq
  ring

theorem polynomial_rate (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (r d e : ℝ),
      Data S M κ K b ρ n P → (∀ i j, (∑ l, A i l*A j l) = correl P i j) →
      Design n P r d → √(relaxed n p) ≤ e → r*d*(decay B p)^2 ≤ e^3 →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*e := by
  have ep := h.eta_pos
  have hp := half_pos ep
  have kp := h.lower.trans_le h.ordered
  obtain ⟨C,S,cp,sp,pop⟩ := deterministic_cube h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨H,T,hp',_,mse⟩ := actual_mse h
  let L := scaleFactor K B (η/2)
  have lp : 0 < L := by unfold L scaleFactor; positivity
  let J := √H
  have jp : 0 < J := sqrt_pos.mpr hp'
  refine ⟨C+1+(J+1)+2*L+2*(J+1)/η,max S T,by positivity,lt_of_lt_of_le sp (le_max_left ..),?_⟩
  intro n p _ _ P A r d e data fac gen re dim
  have rp := relaxed_pos n p
  have epos := (sqrt_pos.mpr rp).trans_le re
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  apply centered_transfer P A ep h.eta_lt (show 0 < C+1 by positivity) jp lp epos data.std fac
  · intro t
    by_cases small : relaxed n p ≤ 1
    · have s : relaxed n p ≤ √(relaxed n p) := by
        apply le_sqrt_of_sq_le
        nlinarith only [rp,small]
      exact (pop n p P A (data.restrict (le_max_left ..)) fac t).trans
        (mul_le_mul (by linarith) (s.trans re) rp.le (by positivity))
    · have one : 1 ≤ e := (Real.one_le_sqrt.mpr (le_of_not_ge small)).trans re
      have mass : rectangleMass P n (cube t) ∈ Icc (0:ℝ) 1 :=
        ⟨measureReal_nonneg,measureReal_le_one⟩
      have rg := curve_range A t
      have bd : |rectangleMass P n (cube t) - curve A t| ≤ 1 :=
        abs_le.mpr ⟨by linarith [mass.1,rg.2],by linarith [mass.2,rg.1]⟩
      exact bd.trans (one.trans (le_mul_of_one_le_left epos.le (by linarith)))
  · intro t ct
    have u := mse n p P A (data.restrict (le_max_right ..)) fac t ct
    rw [centering_identity] at u
    have z : 0 ≤ ∫ x, errSq ν t (meanCDF ν n P t) x ∂sample P n :=
      integral_nonneg (fun x => sq_nonneg _)
    have sm : (meanCDF ν n P t - curve A t)^2 ≤ H*relaxed n p :=
      (le_add_of_nonneg_left z).trans u
    apply le_trans _ (mul_le_mul_of_nonneg_left re jp.le)
    unfold J
    rw [←sqrt_mul hp'.le,←sqrt_sq_eq_abs]
    exact sqrt_le_sqrt sm
  · intro t ct
    have rd : 0 ≤ r*d := by
      rcases gen with ⟨rfl,rfl,_⟩|⟨_,_,load,_⟩
      · norm_num
      exact mul_nonneg load.rn load.dn
    apply (design_variance h.weights gen (radius_nonneg hp ct)).trans
    have z : price B t ≤ L*(decay B p)^2 := price_decay data fac kp hp ct
    apply (mul_le_mul_of_nonneg_left z rd).trans
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left dim lp.le)

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Band -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open Replica
variable {β M κ K b ρ : ℝ}

/-- Explicit sufficient conditions for the dimension and overlap. -/
theorem dimension_bound [NeZero n] [NeZero p] {r d : ℝ}
    (grow : 3*log n ≤ exponent B*log p)
    (sparse : r*d ≤ (p:ℝ)^(exponent B)) :
    r*d*(decay B p)^2 ≤ (1/(n:ℝ))^3 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  apply (mul_le_mul_of_nonneg_right sparse (sq_nonneg _)).trans
  rw [Real.rpow_def_of_pos pp,decay,sq,←exp_add,←exp_add,one_div,←exp_log np,
    ←exp_neg,←exp_nat_mul]
  apply exp_le_exp.mpr
  norm_num
  linarith only [grow]

theorem exponential_growth (B : ℝ) {γ : ℝ} (gp : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, 3*log n ≤ exponent B*log (gaussianDimension γ n) := by
  have a : 0 < exponent B := half_pos (slope_pos B)
  filter_upwards [large_log gp (3/exponent B)] with n h
  rw [div_mul_eq_mul_div,div_le_iff₀ a,mul_comm _ (exponent B)] at h
  exact h

theorem dependent_exponential (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ γ : ℝ, 0 < γ →
    ∀ᶠ n : ℕ in atTop,
      let p := gaussianDimension γ n
      letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
      ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (r d : ℝ),
        Data S M κ K b ρ n P → Representation P A → Load A r d →
        r*d ≤ (p:ℝ)^(exponent B) →
        uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*relaxed n p := by
  obtain ⟨C,S,cp,sp,H⟩ := dependent_second_order h
  refine ⟨C,S,cp,sp,?_⟩
  intro γ gp
  filter_upwards [exponential_growth B gp,eventually_ge_atTop 1] with n g hn
  let p := gaussianDimension γ n
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  intro _ P A r d data law load sparse
  apply H n p P A r d data law load
  exact (dimension_bound (p:=p) g sparse).trans (pow_le_pow_left₀
    (by positivity) (relaxed_floor hn (NeZero.pos p)) 3)

theorem polynomial_exponential (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ γ : ℝ, 0 < γ →
    ∀ᶠ n : ℕ in atTop,
      let p := gaussianDimension γ n
      letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
      ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (r d : ℝ),
        Data S M κ K b ρ n P → (∀ i j, (∑ l, A i l*A j l) = correl P i j) →
        Design n P r d → r*d ≤ (p:ℝ)^(exponent B) →
        uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*√(relaxed n p) := by
  obtain ⟨C,S,cp,sp,H⟩ := polynomial_rate h
  refine ⟨C,S,cp,sp,?_⟩
  intro γ gp
  filter_upwards [exponential_growth B gp,eventually_ge_atTop 1] with n g hn
  let p := gaussianDimension γ n
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  intro _ P A r d data gram gen sparse
  apply H n p P A r d _ data gram gen le_rfl
  have one : 1/(n:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num)
    (show 1 ≤ (n:ℝ) by exact_mod_cast hn) |>.trans (by norm_num)
  have small : 1/(n:ℝ) ≤ √(relaxed n p) := by
    apply le_sqrt_of_sq_le
    exact le_trans (by rw [sq];exact mul_le_of_le_one_right (by positivity) one)
      (relaxed_floor hn (NeZero.pos p))
  exact (dimension_bound (p:=p) g sparse).trans (pow_le_pow_left₀ (by positivity) small 3)

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Scale -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

def sharpScale (n p : ℕ) := (log p)^2/(n:ℝ)

theorem log_window {γ : ℝ} (gp : 0 < γ) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ log (gaussianDimension γ n) ∧ log (gaussianDimension γ n) ≤ 2*(n:ℝ)^γ := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have q := Real.one_le_rpow np gp.le
  let x := (n:ℝ)^γ
  have a := log_le_log (exp_pos x) (Nat.le_ceil (exp x))
  rw [log_exp] at a
  have b : (gaussianDimension γ n : ℝ) ≤ 2*exp x := by
    have u := Nat.ceil_lt_add_one (exp_pos x).le
    have v : 1 ≤ exp x := one_le_exp_iff.mpr (zero_le_one.trans q)
    unfold gaussianDimension
    change (⌈exp x⌉₊ : ℝ) ≤ _
    linarith
  have pos : 0 < (gaussianDimension γ n : ℝ) := by exact_mod_cast gaussianDimension_pos γ n
  have l := log_le_log pos b
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at l
  exact ⟨q.trans a,l.trans (by unfold x; linarith only [q,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])⟩

theorem small_scale {γ τ : ℝ} (gp : 0 < γ) (gu : γ < 1/2) (tp : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, sharpScale n (gaussianDimension γ n) ≤ τ := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t : Tendsto (fun n : ℕ => 4*(n:ℝ)^(-(1-2*γ))) atTop (𝓝 0) := by
    have k := (tendsto_rpow_neg_atTop (show 0 < 1-2*γ by linarith)).comp ht
    simpa only [Function.comp_def,mul_zero] using k.const_mul 4
  filter_upwards [t.eventually (gt_mem_nhds tp),eventually_ge_atTop 1] with n h hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have l := log_window gp n hn
  apply le_trans _ h.le
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans l.1)
    l.2 2) np.le).trans_eq
  rw [show -(1-2*γ) = γ*↑(2:ℕ)-1 by norm_num;ring,rpow_sub np,
    Real.rpow_one,Real.rpow_mul_natCast np.le]
  ring

theorem scale_floor {γ : ℝ} (gp : 0 < γ) (n : ℕ) (hn : 1 ≤ n) :
    1/(n:ℝ) ≤ sharpScale n (gaussianDimension γ n) :=
  div_le_div_of_nonneg_right (one_le_pow₀ (log_window gp n hn).1) (by positivity)

theorem tiny_variance {γ ε : ℝ} (gp : 0 < γ) (eps : 0 < ε) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (decay B (gaussianDimension γ n))^2 ≤
      (ε*sharpScale n (gaussianDimension γ n))^3 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [exponential_growth B gp,ht.eventually (eventually_ge_atTop (1/ε)),
    eventually_ge_atTop 1] with n grow big hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have a : decay B (gaussianDimension γ n) ≤ (1/(n:ℝ))^3 := by
    rw [decay,one_div,←exp_log np,←exp_neg,←exp_nat_mul]
    apply exp_le_exp.mpr
    norm_num; linarith only [grow]
  have b : 1/(n:ℝ) ≤ ε := (div_le_iff₀ np).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ eps).mp big)
  apply (pow_le_pow_left₀ (exp_nonneg _) a 2).trans
  rw [←pow_mul,Nat.mul_comm,pow_mul,sq (1/(n:ℝ))]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul b (scale_floor gp n hn) (by positivity) eps.le) _

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Displacement -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open EmpiricalCube
def columnMean (ν : ProbabilityMeasure ℝ) (n p : ℕ) (t : ℝ) :=
  ∫ w, (q t w)^p ∂weights ν n

theorem mean_column (ν : ProbabilityMeasure ℝ) (n p : ℕ) [NeZero p] (t : ℝ) :
    meanCDF ν n (gaussianRows p) t = columnMean ν n p t :=
  (cdf_first ν t).2

/-- The signed displacement k can be positive or negative. The inputs are
deterministic one-column inequalities at population ranks a + k ± 2e. -/
theorem displacement [NeZero p] (hn : 2 ≤ n) (h : matching ν B) (ep : 0 < η)
    {a k e : ℝ} (ha : a ∈ Icc η (1-η)) (pos : 0 < e)
    (cen : |k|+2*e ≤ η/2)
    (floor : gaussianRectangleConstant*(ell p)^2/(n:ℝ) ≤ η/4)
    (tiny : (decay B p)^2 ≤ e^3)
    (atRank : ∀ t : ℝ, observedCDF n p t = a+k-2*e ∨ observedCDF n p t = a+k+2*e →
      |(observedCDF n p t-columnMean ν n p t)-k| ≤ e) :
    |signedError ν n (gaussianRows p) a - k| ≤
      (2+2*scaleFactor 1 B (η/4))*e := by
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
      (sample (gaussianRows p) n).real (away ν n (gaussianRows p) t e) ≤ L*e := by
    have err : |H t - referenceCDF p t| ≤ η/4 :=
      (gaussian_all_rectangles_log_squared (by omega : 0 < n) (NeZero.pos p)
        (cube_rectangle t)).trans floor
    have b : referenceCDF p t ∈ Icc (η/4) (1-η/4) :=
      ⟨by linarith only [c.1,(abs_le.mp err).2],by linarith only [c.2,(abs_le.mp err).1]⟩
    apply away_bound ν n (gaussianRows p) t pos
    exact (gaussian_fluctuation h (by positivity) n p b).trans (mul_le_mul_of_nonneg_left tiny lp.le)
  have a1 : a+k-rectangleMass (gaussianRows p) n (cube l) ≤ 2*e := by
    change a+k-observedCDF n p l ≤ _
    linarith only [fl]
  have a2 : rectangleMass (gaussianRows p) n (cube u)-(a+k) ≤ 2*e := by
    change observedCDF n p u-(a+k) ≤ _
    linarith only [fu]
  exact (shifted_bracket low high a1 a2 (v l (by unfold H;rw [fl];exact cl)) (v u (by unfold H;rw [fu];exact cu))).trans_eq
    (by unfold L;ring)

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Limit -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

/-- A deterministic asymptotic assertion. The first CDF is the p-th power
of a single spherical probability. The second is a multiplier integral of
a p-th power. Neither cutoff nor joint resampling law occurs here. -/
def ColumnShift (ν : ProbabilityMeasure ℝ) (γ a K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let p := gaussianDimension γ n
    let s := sharpScale n p
    ∀ t : ℝ, observedCDF n p t = a+K*s-2*(ε*s) ∨ observedCDF n p t = a+K*s+2*(ε*s) →
      |(observedCDF n p t-columnMean ν n p t)-K*s| ≤ ε*s

theorem scaled_limit {γ a K : ℝ} (h : matching ν B) (ep : 0 < η)
    (gp : 0 < γ) (gu : γ < 1/2) (ha : a ∈ Icc η (1-η))
    (shift : ColumnShift ν γ a K) :
    Tendsto (scaledGaussianError ν γ a) atTop (𝓝 K) := by
  rw [Metric.tendsto_nhds]
  intro δ dp
  let C := 2+2*scaleFactor 1 B (η/4)
  have cp : 0 < C := by unfold C scaleFactor;positivity
  let ε := (δ/2)/C
  have eps : 0 < ε := by unfold ε;positivity
  have cd : C*ε < δ := by unfold ε;rw [mul_div_cancel₀ _ cp.ne'];linarith
  have u : 0 < |K|+2*ε := by positivity
  have g := gaussianRectangleConstant_pos
  have j : 0 < 4*gaussianRectangleConstant := by positivity
  filter_upwards [shift ε eps, tiny_variance gp eps B,
    small_scale gp gu (by positivity : 0 < (η/2)/(|K|+2*ε)),
    small_scale gp gu (by positivity : 0 < (η/4)/(4*gaussianRectangleConstant)),
    eventually_ge_atTop 2] with n atRank tiny small tight hn
  let p := gaussianDimension γ n
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  let s := sharpScale n p
  have sp : 0 < s := (by positivity : 0 < 1/(n:ℝ)).trans_le (scale_floor gp n (by omega))
  have cen : |K*s|+2*(ε*s) ≤ η/2 := by
    rw [abs_mul,abs_of_pos sp]
    have eq : |K| * s+2*(ε*s) = s*(|K|+2*ε) := by ring
    rw [eq]
    exact (le_div_iff₀ u).mp small
  have floor : gaussianRectangleConstant*(ell p)^2/(n:ℝ) ≤ η/4 := by
    have l : 1 ≤ log p := (log_window gp n (by omega)).1
    have est : (ell p)^2 ≤ (2*log p)^2 :=
      pow_le_pow_left₀ (by unfold ell;linarith) (by unfold ell;linarith) 2
    apply le_trans _ ((le_div_iff₀ j).mp tight)
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left est g.le) (by positivity)).trans_eq
    change _ = sharpScale n p*(4*gaussianRectangleConstant)
    unfold sharpScale
    ring
  have b := displacement (p:=p) (k:=K*s) hn h ep ha (mul_pos eps sp) cen floor tiny atRank
  rw [Real.dist_eq]
  change |signedError ν n (gaussianRows p) a / s - K| < δ
  rw [div_sub' sp.ne',mul_comm s K,abs_div,abs_of_pos sp,div_lt_iff₀ sp]
  exact b.trans_lt (by rw [←mul_assoc]; exact mul_lt_mul_of_pos_right cd sp)

theorem gaussian_limit_of_column_shift {β : ℝ} (h : matching ν B) (ep : 0 < η)
    (bu : β < 1/3)
    (shift : ∀ γ : ℝ, 0 < γ → γ < β → ∀ a ∈ Ioo η (1-η),
      ColumnShift ν γ a ((1-fourthWeight ν)*(a*log (1/a)))) :
    GaussianLimit ν η β := by
  intro γ gp gu a ha
  exact scaled_limit h ep gp (by linarith) ⟨ha.1.le,ha.2.le⟩ (shift γ gp gu a ha)

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Power Shift -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

theorem powers_aux {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (p : ℕ) :
    |x^p-y^p| ≤ p*|x-y| ∧
    |x^p-y^p - p*(x-y)*x^(p-1)| ≤ ((p:ℝ)*|x-y|)^2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    have a : x^p ≤ 1 := pow_le_one₀ hx.1 hx.2
    have b : 0 ≤ x^p := pow_nonneg hx.1 _
    have c : |x| ≤ 1 := (abs_of_nonneg hx.1).trans_le hx.2
    have d : |y^p| ≤ 1 :=
      (abs_of_nonneg (pow_nonneg hy.1 _)).trans_le (pow_le_one₀ hy.1 hy.2)
    constructor
    · rw [show x^(p+1)-y^(p+1) = x*(x^p-y^p)+y^p*(x-y) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,Nat.cast_succ]
      exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) c)
        (mul_le_of_le_one_left (abs_nonneg _) d)).trans (by linarith only [ih.1])
    · have r : (p:ℝ)*x^(p-1)*x = p*x^p := by
        cases p with
        | zero => simp
        | succ p => rw [Nat.succ_sub_one,mul_assoc,pow_succ]
      have eq : x^(p+1)-y^(p+1) - (↑(p+1):ℝ)*(x-y)*x^(p+1-1) =
          x*(x^p-y^p - p*(x-y)*x^(p-1))-(x-y)*(x^p-y^p) := by
        rw [Nat.cast_succ,Nat.add_sub_cancel]
        linear_combination (x-y)*r
      rw [eq]
      apply (abs_sub ..).trans
      rw [abs_mul,abs_mul,Nat.cast_succ]
      apply (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) c).trans ih.2)
        (mul_le_mul_of_nonneg_left ih.1 (abs_nonneg _))).trans
      nlinarith only [sq_nonneg |x-y|,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (sq_nonneg |x-y|)]

theorem lost_factor {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (p : ℕ) [NeZero p] :
    |x^(p-1)-x^p| ≤ 1/(p:ℝ) := by
  have price := single_price (Finset.univ : Finset (Fin p)) (fun _ => x) (fun _ => hx)
  simp only [single,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin,Finset.sum_const,nsmul_eq_mul] at price
  have eq : x^(p-1) - x^p = (1-x)*x^(p-1) := by
    have h : x^(p-1)*x = x^p := by
      rw [←pow_succ,Nat.sub_add_cancel (NeZero.pos p)]
    linarith only [h]
  rw [eq,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (pow_nonneg hx.1 _)),
    le_div_iff₀ (by exact_mod_cast NeZero.pos p : 0 < (p:ℝ))]
  linarith only [price,pow_nonneg hx.1 p]

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Linearize -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

def rankCost (a c ε : ℝ) := (|c|+1)^2 + |c| * (1+|a*c|+2*ε)

theorem rankCost_pos (a c : ℝ) {ε : ℝ} (ep : 0 < ε) : 0 < rankCost a c ε := by
  unfold rankCost; positivity

theorem linearize (p : ℕ) [NeZero p] {x y a c ε s δ : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (rank : x^p = a+(a*c)*s-2*(ε*s) ∨ x^p = a+(a*c)*s+2*(ε*s))
    (ep : 0 < ε) (sp : 0 < s) (du : δ ≤ 1)
    (ps : 1/(p:ℝ) ≤ s)
    (price : rankCost a c ε*s ≤ δ)
    (tail : |(p:ℝ)*(x-y)-c*s| ≤ δ*s) :
    |x^p-y^p-(a*c)*s| ≤ 2*δ*s := by
  have px : (p:ℝ)*|x-y| ≤ (|c|+1)*s := by
    have z := (abs_sub_abs_le_abs_sub ((p:ℝ)*(x-y)) (c*s)).trans tail
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg p),abs_mul,abs_of_pos sp] at z
    linarith only [z,mul_le_mul_of_nonneg_right du sp.le]
  have a1 := (powers_aux hx hy p).2.trans
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) px 2)
  have a2 : |((p:ℝ)*(x-y)-c*s)*x^(p-1)| ≤ δ*s := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hx.1 _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans tail
  have gap : |x^p-a| ≤ (|a*c|+2*ε)*s := by
    rcases rank with g|g <;> rw [g] <;> apply abs_le.mpr <;> constructor <;>
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self (a*c)) sp.le,
        mul_le_mul_of_nonneg_right (neg_le_abs (a*c)) sp.le,mul_pos ep sp]
  have a3 : |(x^(p-1)-a)*(c*s)| ≤ (s+(|a*c|+2*ε)*s)*(|c| * s) := by
    rw [abs_mul,abs_mul,abs_of_pos sp]
    exact mul_le_mul_of_nonneg_right ((abs_sub_le _ (x^p) _).trans
      (add_le_add ((lost_factor hx p).trans ps) gap)) (by positivity)
  have id : x^p-y^p-(a*c)*s =
      (x^p-y^p-p*(x-y)*x^(p-1)) + (((p:ℝ)*(x-y)-c*s)*x^(p-1)) +
        (x^(p-1)-a)*(c*s) := by ring
  rw [id]
  apply (abs_add_le ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add a1 a2)) a3).trans
  have z := mul_le_mul_of_nonneg_right price sp.le
  unfold rankCost at z
  linarith only [z]

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Average -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

def sphereMass (n : ℕ) (t : ℝ) :=
  (iidNormal n).real (Student.selfRoot ⁻¹' Icc (-t) t)

theorem q_meas (t : ℝ) : Measurable (fun w : Fin n → ℝ => q t w) := by
  let E := {z : (Fin n → ℝ) × (Fin n → ℝ) | score z.1 z.2 ≤ t}
  have me : MeasurableSet E := measurableSet_le (by unfold score; fun_prop) measurable_const
  exact (measurable_measure_prodMk_left (ν:=iidNormal n) me).ennreal_toReal

theorem average_shift (p : ℕ) [NeZero p] {a c ε s δ : ℝ}
    (rank : observedCDF n p t = a+(a*c)*s-2*(ε*s) ∨ observedCDF n p t = a+(a*c)*s+2*(ε*s))
    (ep : 0 < ε) (sp : 0 < s) (dp : 0 < δ) (du : δ ≤ 1) (ds : 4*δ ≤ ε)
    (ps : 1/(p:ℝ) ≤ s) (small : |a*c| * s ≤ 1)
    (cost : rankCost a c ε*s ≤ δ)
    {E : Set (Fin n → ℝ)} (me : MeasurableSet E)
    (bad : (weights ν n).real E ≤ δ*s)
    (tail : ∀ w ∉ E, |(p:ℝ)*(sphereMass n t-q t w)-c*s| ≤ δ*s) :
    |observedCDF n p t-columnMean ν n p t-(a*c)*s| ≤ ε*s := by
  let μ := weights ν n
  have hx : sphereMass n t ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hy (w : Fin n → ℝ) : q t w ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have power (w : Fin n → ℝ) : (q t w)^p ∈ Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (hy w).1 p,pow_le_one₀ (hy w).1 (hy w).2⟩
  have mi : Integrable (fun w => (q t w)^p) μ :=
    good_int μ ((q_meas t).pow_const p) power
  let f := fun w : Fin n → ℝ => observedCDF n p t - (q t w)^p - (a*c)*s
  have fi : Integrable f μ := ((integrable_const _).sub mi).sub (integrable_const _)
  have id : (∫ w, f w ∂μ) = observedCDF n p t - columnMean ν n p t - (a*c)*s := by
    unfold f
    erw [integral_sub ((integrable_const (observedCDF n p t)).sub mi) (integrable_const _),
      integral_sub (integrable_const _) mi,integral_const,integral_const,
      measureReal_univ_eq_one,one_smul,one_smul]
    rfl
  rw [←id]
  apply abs_integral_le_integral_abs.trans
  have gi := (integrable_const (μ:=μ) (2*δ*s)).add ((integrable_const (2:ℝ)).indicator me)
  have eq : observedCDF n p t = (sphereMass n t)^p := observed_power n p t
  have bound (w) : |f w| ≤ 2*δ*s+E.indicator (fun _ => (2:ℝ)) w := by
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw]
      have g : |observedCDF n p t-(q t w)^p| ≤ 1 := by
        rw [eq]
        exact abs_le.mpr ⟨by linarith [(power w).2,pow_nonneg hx.1 p],
          by linarith [(power w).1,(show (sphereMass n t)^p ≤ 1 from pow_le_one₀ hx.1 hx.2)]⟩
      apply (abs_sub ..).trans
      rw [abs_mul,abs_of_pos sp]
      linarith only [g,small,mul_pos dp sp]
    rw [indicator_of_not_mem hw,add_zero]
    unfold f
    rw [eq] at rank ⊢
    exact linearize p hx (hy w) rank ep sp du ps cost (tail w hw)
  apply (integral_mono fi.abs gi bound).trans
  change (∫ w, 2*δ*s+E.indicator (fun _ => (2:ℝ)) w ∂μ) ≤ _
  rw [integral_add (integrable_const _) ((integrable_const _).indicator me),
    integral_const,measureReal_univ_eq_one,one_smul,integral_indicator me,setIntegral_const,smul_eq_mul]
  change μ.real E ≤ δ*s at bad
  linarith only [bad,mul_le_mul_of_nonneg_right ds sp.le]

end SelfNormalized.WildCube.Concentration
end
end

/-! ## Scalar -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Concentration
open Experiments Specification PositiveScalar Gaussian
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

/-- The remaining scalar tail expansion. For every positive tolerance δ
the exceptional multiplier set may have mass δ s. The estimate on its
complement involves a single weighted Gaussian column. -/
def ScalarTail (ν : ProbabilityMeasure ℝ) (γ a c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let p := gaussianDimension γ n
    let s := sharpScale n p
    ∀ t : ℝ, (sphereMass n t)^p = a+a*c*s-2*(ε*s) ∨
      (sphereMass n t)^p = a+a*c*s+2*(ε*s) →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (weights ν n).real E ≤ δ*s ∧
      ∀ w ∉ E, |(p:ℝ)*(sphereMass n t-q t w)-c*s| ≤ δ*s

theorem column_of_scalar {γ a c : ℝ} (gp : 0 < γ) (gu : γ < 1/2)
    (est : ScalarTail ν γ a c) : ColumnShift ν γ a (a*c) := by
  intro ε ep
  let δ := min (ε/4) 1
  have dp : 0 < δ := by unfold δ;positivity
  have du : δ ≤ 1 := min_le_right ..
  have ds : 4*δ ≤ ε := by linarith only [show δ ≤ ε/4 from min_le_left ..]
  have rp := rankCost_pos a c ep
  filter_upwards [est ε ep δ dp,large_log gp 1,eventually_ge_atTop 1,
    small_scale gp gu (by positivity : 0 < δ/rankCost a c ε),
    small_scale gp gu (by positivity : 0 < 1/(|a*c|+1))] with n h grow hn tiny small
  let p := gaussianDimension γ n
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  let s := sharpScale n p
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have sp : 0 < s := (one_div_pos.mpr np).trans_le (scale_floor gp n hn)
  have le : (n:ℝ) ≤ (p:ℝ) := (log_le_log_iff np pp).mp (by rwa [one_mul] at grow)
  have ps : 1/(p:ℝ) ≤ s := (one_div_le_one_div_of_le np le).trans (scale_floor gp n hn)
  have u : |a*c| * s ≤ 1 := by
    have j : s*(|a*c|+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp small
    linarith only [sp,j]
  have price : rankCost a c ε*s ≤ δ := by
    rw [mul_comm];exact (le_div_iff₀ rp).mp tiny
  dsimp only
  intro t rank
  have eq : observedCDF n p t = (sphereMass n t)^p := observed_power n p t
  have r : observedCDF n p t = a+(a*c)*s-2*(ε*s) ∨
      observedCDF n p t = a+(a*c)*s+2*(ε*s) := rank
  obtain ⟨E,me,bad,tail⟩ := h t (by rw [eq] at r;exact r)
  exact average_shift p r ep sp dp du ds ps u price me bad tail

theorem gaussian_limit_of_scalar {β : ℝ} (h : matching ν B) (ep : 0 < η)
    (bu : β < 1/3)
    (est : ∀ γ : ℝ, 0 < γ → γ < β → ∀ a ∈ Ioo η (1-η),
      ScalarTail ν γ a ((1-fourthWeight ν)*log (1/a))) :
    GaussianLimit ν η β := by
  apply gaussian_limit_of_column_shift h ep bu
  intro γ gp gu a ha
  rw [show (1-fourthWeight ν)*(a*log (1/a)) = a*((1-fourthWeight ν)*log (1/a)) by ring]
  exact column_of_scalar gp (by linarith) (est γ gp gu a ha)

end SelfNormalized.WildCube.Concentration
end
end
