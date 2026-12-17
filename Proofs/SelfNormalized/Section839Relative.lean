import SelfNormalized.Section839RelativeSpectrum
set_option maxHeartbeats 3500000

/-! Gaussian orthant comparison and integration of a tilted density error.
Adapted from Self_Normalized_Bootstrap.lean, lines 9383–9934, with the
shared orthant, quadratic form, and probability normalization. -/

namespace WildOrthantGeometry
open Real Set MeasureTheory
open scoped BigOperators ENNReal NNReal
noncomputable section

/-- One-dimensional majorant after shifting a Gaussian saddlepoint to zero.
A zero multiplier permits both signs of the displacement. -/
def major (v : ℝ) (z : ℝ) : ℝ :=
  if v = 0 then exp (-|z|) else (Ici (0:ℝ)).indicator (fun x => exp (-(1+v)*x)) z

theorem major_nonneg (v z : ℝ) : 0 ≤ major v z := by
  unfold major; split_ifs
  · exact (exp_pos _).le
  · exact Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _

private theorem exp_abs_mass : (∫ z : ℝ, exp (-|z|)) = 2 := by
  rw [integral_comp_abs (f:=fun x=>exp (-x)), integral_exp_neg_Ioi_zero, mul_one]

theorem major_integrable {v : ℝ} (hv : 0≤v) : Integrable (major v) := by
  by_cases h : v=0
  · subst v
    have eqf : major (0:ℝ) = (fun z : ℝ => exp (-|z|)) := by funext z; simp [major]
    rw [eqf]
    by_contra hn
    have hz := integral_undef hn
    rw [exp_abs_mass] at hz
    norm_num at hz
  · unfold major; simp only [h, if_false]
    exact ((integrableOn_Ici_iff_integrableOn_Ioi).2
      (integrableOn_exp_mul_Ioi (a:=-(1+v)) (by linarith) 0)).integrable_indicator measurableSet_Ici

theorem major_mass {v : ℝ} (hv : 0≤v) : (∫ z, major v z) ≤ 2/(1+v) := by
  by_cases h : v=0
  · subst v
    simp only [major, if_true,add_zero,div_one,exp_abs_mass,le_refl]
  · simp only [major, h, if_false, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    rw [integral_exp_mul_Ioi (by linarith : -(1+v)<0), mul_zero, exp_zero]
    have hp : 0<1+v := by linarith
    rw [neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (by norm_num) hp.le

variable {k : ℕ}
def width (v : Vec k) (i : Fin k) : ℝ := (1 + v i)⁻¹
def box (v : Vec k) : Set (Vec k) := Set.univ.pi (fun i => Icc (0:ℝ) (width v i))

private theorem width_bounds {v : Vec k} (hv : ∀i, 0≤v i) (i : Fin k) :
    0 ≤ width v i ∧ width v i ≤ 1 ∧ v i*width v i ≤ 1 := by
  have h := hv i
  have h1 : 0 < 1+v i := by linarith
  unfold width
  refine ⟨(inv_pos.mpr h1).le, (inv_le_one₀ h1).2 (by linarith), ?_⟩
  rw [← div_eq_mul_inv]; exact (div_le_one h1).mpr (by linarith)

theorem box_mass {v : Vec k} (hv : ∀ i, 0 ≤ v i) :
    (volume : Measure (Vec k)).real (box v) = ∏ i, width v i := by
  unfold box Measure.real
  rw [volume_pi_pi]
  simp_rw [Real.volume_Icc,sub_zero]
  rw [ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (width_bounds hv _).1]

theorem factored_mass {v : Vec k} (hv : ∀ i, 0≤v i) :
    (∫ z : Vec k, ∏ i, major (v i) (z i)) ≤ 2^k * ∏ i, width v i := by
  rw [integral_fintype_prod_eq_prod]
  calc
    _ ≤ ∏ i, (2/(1+v i)) := Finset.prod_le_prod
      (fun i _ => integral_nonneg (major_nonneg (v i))) (fun i _ => major_mass (hv i))
    _ = _ := by simp [width,div_eq_mul_inv, Finset.prod_mul_distrib]

/-- Coordinatewise KKT conditions for the translated orthant.
The original thresholds are x*+d and v is the outward normal R⁻¹ x*. -/
def complementary (d v : Vec k) : Prop := ∀ i, d i ≤ 0 ∧ 0 ≤ v i ∧ (v i = 0 ∨ d i = 0)

theorem tilt_factor {d v z : Vec k} (hc : complementary d v) (hz : z ∈ orthant d) :
    exp (-(∑ i, v i*z i) - ∑ i, |z i|) = ∏ i, major (v i) (z i) := by
  rw [show -(∑ i, v i*z i) - ∑ i, |z i| = ∑ i, (-(v i*z i) - |z i|) by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]]
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : v i = 0
  · simp [major,h]
  · have hz' : 0≤z i := (hc i).2.2.resolve_left h ▸ hz i
    simp only [major,h,if_false, Set.indicator_of_mem (show z i∈Ici (0:ℝ) from hz'),abs_of_nonneg hz']
    congr 1; ring

private theorem box_mem {d v z : Vec k} (hc : complementary d v) (hz : z∈box v) :
    z∈orthant d := by
  intro i
  exact (hc i).1.trans (hz i (Set.mem_univ _)).1

private theorem box_exponent {d v z : Vec k} (hc : complementary d v)
    (hz : z∈box v) {Q : Vec k → ℝ} {B : ℝ} (hB : 0≤B)
    (hq : ∀ y, Q y ≤ B * ∑ i, (y i)^2) :
    ∑ i, v i*z i + Q z / 2 ≤ (1+B/2)*k := by
  have hdz : ∀ i, v i*z i ≤ 1 := fun i =>
    (mul_le_mul_of_nonneg_left (hz i (mem_univ i)).2 (hc i).2.1).trans
    (width_bounds (fun j=>(hc j).2.1) i).2.2
  have hbz : ∀ i, (z i)^2≤1 := by
    intro i
    have a := (hz i (mem_univ _)).1
    have b := (hz i (mem_univ _)).2.trans (width_bounds (fun j=>(hc j).2.1) i).2.1
    nlinarith [mul_nonneg a (sub_nonneg.mpr b)]
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hdz i)
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hbz i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ha hb
  nlinarith [hq z,mul_le_mul_of_nonneg_left hb hB]

private theorem box_meas (v : Vec k) : MeasurableSet (box v) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

def reference (v : Vec k) (Q : Vec k → ℝ) (z : Vec k) : ℝ :=
  exp (-(∑ i, v i*z i)-Q z/2)

private theorem reference_int {d v : Vec k} (hc : complementary d v) (Q : Vec k→ℝ)
    (hQ : Measurable Q) {c : ℝ} (hc' : 0<c) (hlo : ∀ z, c*(∑ i,(z i)^2)≤Q z) :
    IntegrableOn (reference v Q) (orthant d) := by
  let g (z : Vec k) := ∏ i, exp (-(c/2)*(z i)^2)
  have hg : Integrable g := Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq (by linarith : 0<c/2))
  have hmeas : Measurable (reference v Q) := by unfold reference; fun_prop
  apply hg.integrableOn.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (orthant_meas d)] with z hz
  have hvz : 0 ≤ ∑ i, v i*z i := Finset.sum_nonneg fun i _ => by
    rcases (hc i).2.2 with h | h
    · simp [h]
    · exact mul_nonneg (hc i).2.1 (h ▸ hz i)
  dsimp only [g]; rw [← Real.exp_sum,Real.norm_eq_abs,reference,abs_of_pos (exp_pos _),← Finset.mul_sum]
  apply Real.exp_le_exp.mpr; linarith [hlo z]

/-- The multidimensional integration step in the relative Fourier comparison.
Coordinates are displacements from the constrained Gaussian saddlepoint.
A and B control respectively the sign-tilt prefactor and the precision
quadratic form. The output constant is exponential only in the dimension.
Both sides are actual Lebesgue integrals; no Gaussian orthant-mass
comparison or dimension-dependent tail estimate is assumed. -/
theorem gaussian_orthant_comparison {d v : Vec k} (hc : complementary d v)
    (Q : Vec k→ℝ) (hQ : Measurable Q) {c B A : ℝ} (hc' : 0<c) (hB : 0≤B) (hA : 0≤A)
    (hlo : ∀ z, c*(∑ i,(z i)^2)≤Q z) (hhi : ∀ z, Q z≤B*(∑ i,(z i)^2))
    (f : Vec k→ℝ) (hf : IntegrableOn f (orthant d))
    (hp : ∀ z∈orthant d, f z ≤ A^k * exp (-(∑ i,v i*z i) - ∑ i, |z i|)) :
    (∫ z in orthant d, f z) ≤ (2*A*exp (1+B/2))^k *
      ∫ z in orthant d, reference v Q z := by
  let J (z : Vec k) := ∏ i, major (v i) (z i)
  have Jint : Integrable J := Integrable.fintype_prod (fun i=>major_integrable (hc i).2.1)
  have Jpos (z : Vec k) : 0≤J z := Finset.prod_nonneg fun i _ => major_nonneg (v i) (z i)
  have hv (i : Fin k) := (hc i).2.1
  have hup : (∫ z in orthant d, f z) ≤ (2*A)^k * ∏ i,width v i := by
    calc
      _ ≤ ∫ z in orthant d, A^k*J z := setIntegral_mono_on hf (Jint.const_mul _).integrableOn
        (orthant_meas d) fun z hz => by simpa only [tilt_factor hc hz] using hp z hz
      _ = A^k * ∫ z in orthant d, J z := integral_const_mul _ _
      _ ≤ A^k * ∫ z, J z := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral Jint (ae_of_all _ Jpos)) (pow_nonneg hA _)
      _ ≤ A^k*(2^k*∏ i, width v i) := mul_le_mul_of_nonneg_left (factored_mass hv) (pow_nonneg hA _)
      _ = _ := by rw [mul_pow]; ring
  have hint := reference_int hc Q hQ hc' hlo
  have hbox := setIntegral_ge_of_const_le (μ:=volume) (c:=exp (-((1+B/2)*k))) (box_meas v)
    (show (volume : Measure (Vec k)) (box v) ≠ ⊤ by
      unfold box; rw [volume_pi_pi]
      exact ENNReal.prod_ne_top (fun i _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (f:=reference v Q) (fun z hz=> Real.exp_le_exp.mpr (by linarith [box_exponent hc hz hB hhi]))
    (hint.mono_set (fun _ hz=>box_mem hc hz))
  rw [box_mass hv] at hbox
  have hlow := hbox.trans (setIntegral_mono_set hint (ae_of_all _ fun z => (exp_pos _).le)
    (ae_of_all _ fun z hz=>box_mem hc hz))
  have he : exp (1+B/2)^k * exp (-((1+B/2)*k)) = 1 := by
    rw [←Real.exp_nat_mul, ←Real.exp_add]; convert Real.exp_zero using 2; ring
  calc
    _ ≤ _ := hup
    _ = (2*A*exp (1+B/2))^k * (exp (-((1+B/2)*k))* ∏ i,width v i) := by
      rw [mul_pow (2*A),mul_assoc, ← mul_assoc (exp _ ^ k),he,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)


private theorem bil_expand (H : Fin k → Fin k → ℝ) (u z : Vec k) :
    bil H (u+z) (u+z) = bil H u u + bil H u z + bil H z u + bil H z z := by
  simp only [bil,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]; ring

private theorem bil_symm (H : Fin k → Fin k → ℝ) (hs : ∀ i j,H i j=H j i) (u z : Vec k) :
    bil H u z = bil H z u := by
  unfold bil
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i j]; ring

private theorem dot_comm (u z : Vec k) : dot u z = dot z u := by
  unfold dot; apply Finset.sum_congr rfl; intro i _; ring

def realSign (x : ℝ) : ℝ := if x<0 then -1 else if 0<x then 1 else 0
def signs (z : Vec k) : Vec k := fun i => realSign (z i)
private theorem dot_signs (z : Vec k) : dot (signs z) z = ∑ i, |z i| := by
  unfold dot signs
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (z i) 0 with h|h|h
  · simp [realSign,h,abs_of_neg h]
  · simp [h,realSign]
  · simp [realSign,h,(not_lt_of_ge h.le),abs_of_pos h]

private theorem sign_squares (z : Vec k) : (∑ i,(signs z i)^2)≤(k:ℝ) := by
  have h (i:Fin k) : (signs z i)^2≤1 := by
    unfold signs
    unfold realSign; split_ifs <;> norm_num
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i)

private theorem measurable_quad (H : Fin k → Fin k → ℝ) :
    Measurable (fun z : Vec k=>bil H z z) := by unfold bil; fun_prop

private theorem measurable_signs : Measurable (@signs k) := by
  apply measurable_pi_lambda
  intro i
  unfold signs realSign
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _))
      measurable_const measurable_const)

/-- The sign tilt in the Gaussian orthant lemma, for symmetric covariance R
and precision H, in coordinates z=y−x*. The two linear identities say
Rv=x* and Hx*=v. They follow from inverse matrices when x* is given.
The positive Gaussian normalization factor is left outside both integrals.
In particular the inequality retains the whole Gaussian orthant probability. -/
theorem gaussian_saddlepoint {d v x : Vec k} (hc : complementary d v)
    (R H : Fin k→Fin k→ℝ) (rs:∀ i j,R i j=R j i) (hs:∀ i j,H i j=H j i)
    (rx:∀ z,bil R v z = dot x z) (hx:∀ z,bil H x z = dot v z)
    {c B K : ℝ} (hc' : 0<c) (hB : 0≤B) (hK : 0≤K)
    (hlo : ∀ z, c*(∑ i,(z i)^2)≤bil H z z) (hhi : ∀ z,bil H z z≤B*(∑ i,(z i)^2))
    (hr : ∀ z, bil R z z ≤ K*(∑ i, (z i)^2)) :
    (∫ z in orthant d, exp (bil R (v+signs z) (v+signs z)/2 - dot (v+signs z) (x+z))) ≤
      (2*exp (K/2)*exp (1+B/2))^k * ∫ z in orthant d, exp (-(bil H (x+z) (x+z))/2) := by
  let G (z : Vec k) := reference v (fun u=>bil H u u) z
  let F (z : Vec k) := exp (bil R (signs z) (signs z)/2 -dot v z - ∑ i,|z i|)
  let A := exp (K/2)
  have hp (z : Vec k) : F z ≤ A^k*exp (-(∑ i,v i*z i)-∑ i,|z i|) := by
    have hz := (hr (signs z)).trans (mul_le_mul_of_nonneg_left (sign_squares z) hK)
    unfold F A dot
    rw [← Real.exp_nat_mul,←Real.exp_add]; apply exp_le_exp.mpr; nlinarith
  let J (z : Vec k) := ∏ i,major (v i) (z i)
  have jm : Integrable J := Integrable.fintype_prod (fun i=>major_integrable (hc i).2.1)
  have fm : Measurable F := by
    unfold F dot
    have hq := ((measurable_quad R).comp measurable_signs).div_const 2
    exact ((hq.sub (by fun_prop)).sub (by fun_prop)).exp
  have fi : IntegrableOn F (orthant d) := by
    apply (jm.const_mul (A^k)).integrableOn.mono' fm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (orthant_meas d)] with z hz
    rw [Real.norm_eq_abs,abs_of_pos (show 0<F z from exp_pos _)]
    simpa only [J,tilt_factor hc hz] using hp z
  have main := gaussian_orthant_comparison hc _ (measurable_quad H) hc' hB (exp_pos (K/2)).le
    hlo hhi F fi (fun z _=>hp z)
  let E := exp (-(dot v x)/2)
  have ef (z : Vec k) :
      exp (bil R (v+signs z) (v+signs z)/2-dot (v+signs z) (x+z)) = E*F z := by
    have de : dot (v+signs z) (x+z) = dot v x+dot v z+dot (signs z) x+dot (signs z) z := by
      simp only [dot,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]; ring
    unfold F E; rw [← exp_add,bil_expand,de,rx v,bil_symm R rs (signs z) v,rx (signs z),
       dot_comm x (signs z),dot_comm x v, dot_signs]
    congr 1; ring
  have eg (z : Vec k) : exp (-(bil H (x+z) (x+z))/2) = E*G z := by
    unfold E G reference
    rw [←exp_add,bil_expand,hx x,bil_symm H hs z x,hx z]
    unfold dot; congr 1; ring
  simp_rw [ef,eg]
  rw [integral_const_mul,integral_const_mul]
  change E*(∫ z in orthant d,F z) ≤ _*(E*∫ z in orthant d,G z)
  calc
    _ ≤ E*((2*A*exp (1+B/2))^k*∫ z in orthant d,G z) :=
      mul_le_mul_of_nonneg_left main (exp_pos _).le
    _ = _ := by dsimp [A]; ring

/-- The variational inequalities of a quadratic minimized on a lower
orthant force the complementary slackness conditions used in the integral. -/
theorem orthant_quadratic_complementary {d v : Vec k} {B : ℝ} (hB : 0≤B)
    (hfeas : ∀ i, d i ≤ 0) (hdir : ∀ i h, d i ≤ h → 0 ≤ 2*v i*h+B*h^2) :
    complementary d v := by
  have bpos : 0 < B+1 := by linarith
  intro i
  have hi := hfeas i
  have hv : 0 ≤ v i := by
    by_contra! hn
    let u := -(v i)/(B+1)
    have hu : 0 < u := div_pos (neg_pos.mpr hn) bpos
    have hb : u*(B+1) = -(v i) := div_mul_cancel₀ _ bpos.ne'
    have hg := hdir i u (hi.trans hu.le)
    nlinarith [mul_pos hu (by nlinarith : 0 < -(2*v i+B*u))]
  refine ⟨hi,hv,?_⟩
  by_contra! hn
  have hd : d i < 0 := lt_of_le_of_ne hi hn.2
  have hvp : 0 < v i := lt_of_le_of_ne hv (Ne.symm hn.1)
  let u := min (-(d i)) (v i/(B+1))
  have hu : 0 < u := lt_min (neg_pos.mpr hd) (div_pos hvp bpos)
  have hd' : d i ≤ -u := by linarith [show u ≤ -(d i) from min_le_left _ _]
  have ht : u*(B+1) ≤ v i := (le_div_iff₀ bpos).mp (min_le_right _ _)
  have hg := hdir i (-u) hd'
  nlinarith [mul_pos hu (by nlinarith : 0 < 2*v i-B*u)]

private def step (i : Fin k) (h : ℝ) : Vec k := fun j => if j=i then h else 0

private theorem dot_step (v : Vec k) (i : Fin k) (h : ℝ) : dot v (step i h) = v i*h := by
  classical
  simp [dot,step,mul_ite]

private theorem step_norm (i : Fin k) (h : ℝ) : (∑ j,(step i h j)^2)=h^2 := by
  classical
  simp [step,ite_pow]

/-- Apply the sign-tilt integral bound at an actual minimizer of the
quadratic on an orthant.  The feasibility and optimality assumptions
obtain the multiplier signs including their behavior on inactive faces. -/
theorem gaussian_saddlepoint_at_minimum {t x v : Vec k}
    (R H : Fin k→Fin k→ℝ) (rs:∀ i j,R i j=R j i) (hs:∀ i j,H i j=H j i)
    (rx:∀ z,bil R v z = dot x z) (hx:∀ z,bil H x z = dot v z)
    {c B K : ℝ} (hc : 0<c) (hB : 0≤B) (hK : 0≤K)
    (hlo : ∀ z, c*(∑ i,(z i)^2)≤bil H z z) (hhi : ∀ z,bil H z z≤B*(∑ i,(z i)^2))
    (hr : ∀ z, bil R z z ≤ K*(∑ i, (z i)^2)) (hxO : x ∈ orthant t)
    (hmin : ∀ y∈orthant t,bil H x x ≤ bil H y y) :
    (∫ z in orthant (t-x), exp (bil R (v+signs z) (v+signs z)/2 - dot (v+signs z) (x+z))) ≤
      (2*exp (K/2)*exp (1+B/2))^k * ∫ z in orthant (t-x), exp (-(bil H (x+z) (x+z))/2) := by
  apply gaussian_saddlepoint _ R H rs hs rx hx hc hB hK hlo hhi hr
  apply orthant_quadratic_complementary hB
  · intro i; exact sub_nonpos.mpr (hxO i)
  · intro i h hh
    have hf : x+step i h ∈ orthant t := by
      intro j
      by_cases he : j=i
      · subst j; change t i-x i ≤ h at hh; simp [Pi.add_apply,step]; linarith
      · simpa [Pi.add_apply,step,he] using hxO j
    have hv := hmin _ hf
    rw [bil_expand,bil_symm H hs (step i h) x,hx (step i h),dot_step] at hv
    have hb := hhi (step i h)
    rw [step_norm] at hb
    linarith

private theorem orthant_translate (x t : Vec k) (f : Vec k → ℝ) :
    (∫ y in orthant t, f y) = ∫ z in orthant (t-x), f (x+z) := by
  rw [← integral_indicator (orthant_meas t), ← integral_add_left_eq_self ((orthant t).indicator f) x,
    ← integral_indicator (orthant_meas (t-x))]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have eqs : x+z ∈ orthant t ↔ z ∈ orthant (t-x) := by
    constructor
    · intro h i; have hh := h i; change t i ≤ x i+z i at hh; change t i-x i ≤ z i; linarith
    · intro h i; have hh := h i; change t i-x i ≤ z i at hh; change t i ≤ x i+z i; linarith
  by_cases hz : x+z∈orthant t
  · simp [Set.indicator_of_mem,hz,eqs.mp hz]
  · have hz2 := mt eqs.mpr hz
    simp [hz,hz2]

private theorem gaussian_normalizer (H : Fin k→Fin k→ℝ) {c : ℝ}
    (hc : 0<c) (hlo : ∀ z, c*(∑ i,(z i)^2)≤bil H z z) :
    0 < (∫ y : Vec k, exp (-(bil H y y)/2)) ∧
      (∫ y : Vec k, exp (-(bil H y y)/2)) ≤ sqrt (π/(c/2))^k := by
  let f (y : Vec k) := exp (-(bil H y y)/2)
  let g (z : Vec k) := ∏ i, exp (-(c/2)*(z i)^2)
  have ig : Integrable g := Integrable.fintype_prod (fun _=>integrable_exp_neg_mul_sq (by linarith : 0<c/2))
  have fg (y : Vec k) : f y ≤ g y := by
    unfold f g
    rw [← Real.exp_sum,←Finset.mul_sum]
    apply exp_le_exp.mpr
    linarith [hlo y]
  have fm : Measurable f := by unfold f bil; fun_prop
  have fi : Integrable f := ig.mono' fm.aestronglyMeasurable (ae_of_all _ fun y=> by
    rw [Real.norm_eq_abs,abs_of_pos (show 0<f y from exp_pos _)]; exact fg y)
  refine ⟨integral_exp_pos fi,(integral_mono fi ig fg).trans_eq ?_⟩
  unfold g
  rw [integral_fintype_prod_eq_pow (Fin k) (fun u : ℝ=>exp (-(c/2)*u^2)),integral_gaussian]
  simp

/-- The projected Gaussian inequality with the actual normalized orthant
mass and the dimension dependence explicit (Lemma on integrating a tilted
density bound on an orthant). The precision and covariance are only applied
as inverses to the saddlepoint normal and location. -/
theorem gaussian_saddlepoint_probability {t x v : Vec k}
    (R H : Fin k→Fin k→ℝ) (rs:∀ i j,R i j=R j i) (hs:∀ i j,H i j=H j i)
    (rx:∀ z,bil R v z = dot x z) (hx:∀ z,bil H x z = dot v z)
    {c B K : ℝ} (hc : 0<c) (hB : 0≤B) (hK : 0≤K)
    (hlo : ∀ z, c*(∑ i,(z i)^2)≤bil H z z) (hhi : ∀ z,bil H z z≤B*(∑ i,(z i)^2))
    (hr : ∀ z, bil R z z ≤ K*(∑ i, (z i)^2)) (hxO : x ∈ orthant t)
    (hmin : ∀ y∈orthant t,bil H x x ≤ bil H y y) :
    (∫ y in orthant t, exp (bil R (v+signs (y-x)) (v+signs (y-x))/2 - dot (v+signs (y-x)) y))
     ≤ (2*exp (K/2)*exp (1+B/2)*sqrt (π/(c/2)))^k * gaussianOrthantMass H t := by
  let f (y : Vec k) := exp (-(bil H y y)/2)
  let Z := ∫ y : Vec k,f y
  let A := 2*exp (K/2)*exp (1+B/2)
  have hi := gaussian_saddlepoint_at_minimum R H rs hs rx hx hc hB hK hlo hhi hr hxO hmin
  rw [orthant_translate x t]
  simp only [add_sub_cancel_left] at *
  change _ ≤ (A*_ )^k * gaussianOrthantMass H t
  have hmass : (∫ z in orthant (t-x),f (x+z)) = gaussianOrthantMass H t * Z := by
    rw [←orthant_translate]
    exact (div_mul_cancel₀ _ (gaussian_normalizer H hc hlo).1.ne').symm
  change _ ≤ A^k * ∫ z in orthant (t-x),f (x+z) at hi
  rw [hmass] at hi
  have hpos : 0 ≤ A^k * gaussianOrthantMass H t := by
    have : 0 ≤ gaussianOrthantMass H t := div_nonneg (integral_nonneg fun _=>(exp_pos _).le)
      (gaussian_normalizer H hc hlo).1.le
    exact mul_nonneg (pow_nonneg (by dsimp [A]; positivity) _) this
  calc
    _ ≤ _ := hi
    _ = (A^k*gaussianOrthantMass H t)*Z := by ring
    _ ≤ (A^k*gaussianOrthantMass H t)*sqrt (π/(c/2))^k :=
      mul_le_mul_of_nonneg_left (gaussian_normalizer H hc hlo).2 hpos
    _ = _ := by rw [mul_pow]; ring

/-- Existence of the constrained minimizer follows by minimizing over a
compact product of intervals containing the entire relevant sublevel set. -/
theorem orthant_minimum (H : Fin k→Fin k→ℝ) (t : Vec k) {c : ℝ} (hc : 0<c)
    (hlo : ∀ z, c*(∑ i,(z i)^2)≤bil H z z) :
    ∃ x∈orthant t,∀ y∈orthant t,bil H x x≤bil H y y := by
  let U : ℝ := 1+bil H t t/c
  let C : Set (Vec k) := Set.univ.pi fun i=>Icc (t i) U
  have hbound {y : Vec k} (hy : bil H y y≤bil H t t) (i : Fin k) : y i ≤ U := by
    have hs : (y i)^2 ≤ ∑ j,(y j)^2 := Finset.single_le_sum (fun j _=>sq_nonneg (y j)) (Finset.mem_univ _)
    have hq : (y i)^2 ≤ bil H t t/c := (le_div_iff₀ hc).2 (by
      linarith [mul_le_mul_of_nonneg_left hs hc.le,hlo y])
    dsimp [U]; nlinarith [sq_nonneg (y i-1)]
  have ht : t∈C := fun i _=>⟨le_rfl,hbound le_rfl i⟩
  have hcompact : IsCompact C := isCompact_univ_pi (fun _=>isCompact_Icc)
  have cont : Continuous (fun z : Vec k => bil H z z) := by unfold bil; fun_prop
  obtain ⟨x,hx,hm⟩ := hcompact.exists_isMinOn ⟨t,ht⟩ cont.continuousOn
  refine ⟨x,fun i=>(hx i (mem_univ _)).1,?_⟩
  intro y hy
  rcases le_total (bil H y y) (bil H t t) with h | h
  · exact hm (show y∈C from fun i _=>⟨hy i,hbound h i⟩)
  · exact (hm ht).trans h

/-- A symmetric positive-definite Gaussian admits a sign tilt on any
orthant satisfying the uniform, dimension-explicit relative integral
comparison. It holds simultaneously for all thresholds. -/
theorem exists_gaussian_orthant_tilt
    (R H : Matrix (Fin k) (Fin k) ℝ) (rs:∀ i j,R i j=R j i) (hs:∀ i j,H i j=H j i)
    (hinv : H*R=1) {c B K : ℝ} (hc : 0<c) (hB : 0≤B) (hK : 0≤K)
    (hlo : ∀ z, c*(∑ i,(z i)^2)≤bil H z z) (hhi : ∀ z,bil H z z≤B*(∑ i,(z i)^2))
    (hr : ∀ z, bil R z z ≤ K*(∑ i, (z i)^2)) (t : Vec k) :
    ∃ x∈orthant t, (∀ y∈orthant t,bil H x x ≤ bil H y y) ∧
      let v := Matrix.vecMul x H
      (∫ y in orthant t, exp (bil R (v+signs (y-x)) (v+signs (y-x))/2 - dot (v+signs (y-x)) y))
        ≤ (2*exp (K/2)*exp (1+B/2)*sqrt (π/(c/2)))^k * gaussianOrthantMass H t := by
  obtain ⟨x,ht,hm⟩ := orthant_minimum H t hc hlo
  refine ⟨x,ht,hm,?_⟩
  apply gaussian_saddlepoint_probability R H rs hs _ (bil_matrix_vec H x) hc hB hK hlo hhi hr ht hm
  intro z
  rw [bil_matrix_vec,Matrix.vecMul_vecMul,hinv,Matrix.vecMul_one]


/-- Explicit admissible tilt radius and passage from pointwise error of
two densities to a relative Gaussian orthant error. The Gaussian constant
is independent of the desired error power and the projection budget. -/
theorem relative_density_orthant
    (R H : Matrix (Fin k) (Fin k) ℝ) (rs:∀ i j,R i j=R j i) (hs:∀ i j,H i j=H j i)
    (hinv : H*R=1) {c B K κ : ℝ} (hc : 0<c) (hB : 0≤B) (hK : 0≤K) (hκ : 0<κ)
    (hlo : ∀ z, c*(∑ i,(z i)^2)≤bil H z z) (hhi : ∀ z,bil H z z≤B*(∑ i,(z i)^2))
    (hr : ∀ z, bil R z z ≤ K*(∑ i, (z i)^2)) (hrlo : ∀ z, κ*(∑ i,(z i)^2) ≤ bil R z z)
    (t : Vec k) (h ε : ℝ) (ht : ∀ i, |t i|≤h) (hε : 0≤ε)
    (f g : Vec k→ℝ) (hf : Integrable f) (hg : Integrable g)
    (contour : ∀ y∈orthant t, ∀ a : Vec k,
      (∑ i,(a i)^2) ≤ 2*((B/κ)*((k:ℝ)*h^2)+(k:ℝ)) →
      |f y-g y| ≤ ε*exp (bil R a a/2-dot a y)) :
    |(∫ y in orthant t,f y)-(∫ y in orthant t,g y)| ≤
       ε*(2*exp (K/2)*exp (1+B/2)*sqrt (π/(c/2)))^k * gaussianOrthantMass H t := by
  obtain ⟨x,xt,xmin,hweight⟩ := exists_gaussian_orthant_tilt R H rs hs hinv hc hB hK hlo hhi hr t
  let v := Matrix.vecMul x H
  have hx (z) : bil H x z = dot v z := bil_matrix_vec H x z
  have rx (z) : bil R v z = dot x z := by
    unfold v;rw [bil_matrix_vec,Matrix.vecMul_vecMul,hinv,Matrix.vecMul_one]
  have qv : bil R v v = bil H x x := by rw [rx,hx,dot_comm]
  have tq : (∑ i,(t i)^2) ≤ (k:ℝ)*h^2 := by
    have b (i:Fin k) : (t i)^2≤h^2 := by
      rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>b i)
  have bv : (∑ i,(v i)^2) ≤ (B/κ)*((k:ℝ)*h^2) := by
    have H1 := hrlo v
    rw [qv] at H1
    have H2 := xmin t (show t∈orthant t from fun _=>le_rfl)
    have H3 := (hhi t).trans (mul_le_mul_of_nonneg_left tq hB)
    calc
      _ ≤ bil H x x/κ := by apply (le_div_iff₀ hκ).mpr; linarith
      _ ≤ (B*((k:ℝ)*h^2))/κ := div_le_div_of_nonneg_right (H2.trans H3) hκ.le
      _ = _ := by ring
  have ab (z : Vec k) : (∑ i,((v+signs z) i)^2) ≤
      2*((B/κ)*((k:ℝ)*h^2)+(k:ℝ)) := by
    have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>show ((v+signs z) i)^2≤
        2*((v i)^2+(signs z i)^2) by dsimp; nlinarith [sq_nonneg (v i-signs z i)])
    rw [←Finset.mul_sum,Finset.sum_add_distrib] at e
    linarith [sign_squares z]
  have comp : complementary (t-x) v := by
    apply orthant_quadratic_complementary hB
    · intro i;exact sub_nonpos.mpr (xt i)
    · intro i s hh
      have feas : x+step i s ∈ orthant t := by
        intro j
        by_cases e:j=i
        · subst j;change t i-x i ≤ s at hh;simp [Pi.add_apply,step];linarith
        · simpa [Pi.add_apply,step,e] using xt j
      have hv := xmin _ feas
      rw [bil_expand,bil_symm H hs (step i s) x,hx (step i s),dot_step] at hv
      have sq := hhi (step i s)
      rw [step_norm] at sq
      linarith
  let a := fun y => v+signs (y-x)
  let E := fun y => exp (bil R (a y) (a y)/2-dot (a y) y)
  let J := fun y : Vec k => ∏ i, major (v i) (y i-x i)
  have ji : Integrable J := Integrable.fintype_prod (fun i=>(major_integrable (comp i).2.1).comp_sub_right (x i))
  have em : Measurable E := by
    have ha : Measurable a := measurable_const.add (measurable_signs.comp (measurable_id.sub_const x))
    unfold E dot
    apply Measurable.exp
    exact (((measurable_quad R).comp ha).div_const 2).sub (Finset.measurable_sum _ (fun i _=>
      ((measurable_pi_apply i).comp ha).mul (measurable_pi_apply i)))
  have ei : IntegrableOn E (orthant t) := by
    apply (ji.const_mul (exp (-(dot v x)/2+K*k/2))).integrableOn.mono' em.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (orthant_meas t)] with y hy
    let z := y-x
    have hz : z∈orthant (t-x) := fun i=> sub_le_sub_right (hy i) (x i)
    have ey : y=x+z := by dsimp [z];abel
    have gs := (hr (signs z)).trans (mul_le_mul_of_nonneg_left (sign_squares z) hK)
    have id : dot (v+signs z) (x+z)=dot v x+dot v z+dot (signs z) x+dot (signs z) z := by
      unfold dot;simp only [Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib];ring
    change ‖exp (bil R (v+signs z) (v+signs z)/2-dot (v+signs z) y)‖ ≤ _*∏ i,major (v i) (z i)
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),←tilt_factor comp hz,←Real.exp_add,ey,id,
       bil_expand,bil_symm R rs (signs z) v,rx v,rx (signs z),dot_comm x (signs z),dot_comm x v,dot_signs]
    apply Real.exp_le_exp.mpr; unfold dot at *;linarith
  rw [←integral_sub hf.integrableOn hg.integrableOn]
  apply abs_integral_le_integral_abs.trans
  have m := setIntegral_mono_on (hf.sub hg).abs.integrableOn (ei.const_mul ε) (orthant_meas t)
    (fun y hy => contour y hy (a y) (ab (y-x)))
  apply m.trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hweight hε).trans_eq (by ring)

#print axioms relative_density_orthant
end
end WildOrthantGeometry
