import SelfNormalized.Section839Relative
noncomputable section
set_option maxHeartbeats 4500000
/-! ## Gaussian orthant shifts and covariance changes -/

section
open Real Set MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace WildOrthantGeometry

private theorem exp_mix (x y : ℝ) {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) :
    exp ((1-q)*x+q*y) ≤ (1-q)*exp x + q*exp y := by
  let m := (1-q)*x+q*y
  have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-m)) (sub_nonneg.mpr h1)
  have hy := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-m)) hq
  have e : (1-q)*(x-m+1)+q*(y-m+1)=1 := by dsimp [m]; ring
  have h := mul_le_mul_of_nonneg_right (e ▸ add_le_add hx hy) (Real.exp_nonneg m)
  simpa only [one_mul,add_mul,mul_assoc,← Real.exp_add,sub_add_cancel] using h

/-- Integral form of exponential interpolation. Upper bounds on the two
endpoint integrals may be used, also for restricted measures. -/
private theorem mixed_exp_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f h : α → ℝ) {A B q : ℝ} (a : 0<A) (b : 0<B) (q0 : 0≤q) (q1 : q≤1)
    (fi : Integrable (fun x => exp (f x)) μ) (hi : Integrable (fun x => exp (h x)) μ)
    (fa : (∫ x, exp (f x) ∂μ) ≤ A) (hb : (∫ x, exp (h x) ∂μ) ≤ B)
    (mi : Integrable (fun x => exp ((1-q)*f x+q*h x)) μ) :
    (∫ x, exp ((1-q)*f x+q*h x) ∂μ) ≤ exp ((1-q)*log A+q*log B) := by
  let C := exp ((1-q)*log A+q*log B)
  have cp : 0<C := exp_pos _
  have pt (x) : exp ((1-q)*f x+q*h x) ≤
      (C*((1-q)/A))*exp (f x)+(C*(q/B))*exp (h x) := by
    have w := mul_le_mul_of_nonneg_left (exp_mix (f x-log A) (h x-log B) q0 q1) cp.le
    rw [show C*exp ((1-q)*(f x-log A)+q*(h x-log B))=exp ((1-q)*f x+q*h x) by
      dsimp only [C]; rw [← Real.exp_add]; congr 1; ring] at w
    simpa only [Real.exp_sub,Real.exp_log a,Real.exp_log b] using
      (w.trans_eq (by rw [Real.exp_sub,Real.exp_sub,Real.exp_log a,Real.exp_log b]; ring))
  have hf := fi.const_mul (C*((1-q)/A))
  have hh := hi.const_mul (C*(q/B))
  have H := integral_mono mi (hf.add hh) pt
  simp only [Pi.add_apply] at H
  rw [integral_add hf hh,integral_const_mul,integral_const_mul] at H
  have H₁ := mul_le_mul_of_nonneg_left fa (mul_nonneg cp.le (div_nonneg (sub_nonneg.mpr q1) a.le))
  have H₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg cp.le (div_nonneg q0 b.le))
  exact H.trans ((add_le_add H₁ H₂).trans_eq (by change _=C; field_simp; ring))

variable {k : ℕ}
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


private theorem scale_bil_left (H : Fin k → Fin k → ℝ) (v z : Vec k) (s : ℝ) :
    bil H (s • v) z = s*bil H v z := by
  simp only [bil,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

private theorem scale_bil_right (H : Fin k → Fin k → ℝ) (v z : Vec k) (s : ℝ) :
    bil H v (s • z) = s*bil H v z := by
  unfold bil
  simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private def logKernel (H : Fin k → Fin k → ℝ) (x : Vec k) : ℝ := -bil H x x/2

private theorem kernel_integrable (H : Fin k→Fin k→ℝ) {c : ℝ} (cp : 0<c)
    (low : ∀ z, c*(∑i,(z i)^2) ≤ bil H z z) :
    Integrable (fun z => exp (logKernel H z)) := by
  by_contra bad
  have h := (gaussian_normalizer H cp low).1
  change 0 < ∫ z, exp (logKernel H z) at h
  rw [integral_undef bad] at h
  exact (lt_irrefl _ h)

private theorem orthant_volume_ne_zero (t : Vec k) : volume (orthant t) ≠ 0 := by
  have e : orthant t = Set.univ.pi (fun i => Ici (t i)) := by ext z; simp [orthant]; rfl
  rw [e,volume_pi_pi]
  simp

theorem gaussianMass_pos_one (H : Fin k → Fin k → ℝ) {c : ℝ} (cp : 0<c)
    (low : ∀ z, c*(∑i,(z i)^2) ≤ bil H z z) (t : Vec k) :
    0 < gaussianOrthantMass H t ∧ gaussianOrthantMass H t ≤ 1 := by
  have ki := kernel_integrable H cp low
  have zp := (gaussian_normalizer H cp low).1
  haveI : NeZero ((volume : Measure (Vec k)).restrict (orthant t)) :=
    ⟨by intro e; exact orthant_volume_ne_zero t (by simpa using congrArg (fun m : Measure (Vec k) => m univ) e)⟩
  refine ⟨div_pos (integral_exp_pos ki.integrableOn) zp, (div_le_one zp).2 ?_⟩
  exact setIntegral_le_integral ki (ae_of_all _ (fun _ => (exp_pos _).le))

/-- Completion of the square along a displacement u. No symmetry convention
is needed for the bilinear cross terms. -/
private theorem bil_expand (H : Fin k → Fin k → ℝ) (u z : Vec k) :
    bil H (u+z) (u+z) = bil H u u + bil H u z + bil H z u + bil H z z := by
  simp only [bil,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]; ring

private theorem kernel_interp (H : Fin k → Fin k → ℝ) (u z : Vec k)
    {q : ℝ} (q0 : 0<q) :
    logKernel H (u+z) = (1-q)*logKernel H z+q*logKernel H (q⁻¹ • u+z)+
      (1-q)/(2*q)*bil H u u := by
  simp only [logKernel,bil_expand,scale_bil_left,scale_bil_right]
  field_simp; ring

/-- Gaussian translation bound on the log probability of the actual orthant.
The tuning parameter q can depend on the threshold and block dimension. -/
theorem gaussian_orthant_shift_upper (H : Fin k → Fin k → ℝ) {c q : ℝ} (cp : 0<c)
    (low : ∀ z, c*(∑i,(z i)^2) ≤ bil H z z) (t u : Vec k) (q0 : 0<q) (q1 : q≤1) :
    log (gaussianOrthantMass H (t+u)) ≤
      (1-q)*log (gaussianOrthantMass H t)+(1-q)/(2*q)*bil H u u := by
  let K := logKernel H
  let μ := (volume : Measure (Vec k)).restrict (orthant t)
  let Z := ∫ z, exp (K z)
  let A := ∫ z, exp (K z) ∂μ
  let h := q⁻¹ • u
  let s := (1-q)/(2*q)*bil H u u
  have ki := kernel_integrable H cp low
  have zp : 0<Z := (gaussian_normalizer H cp low).1
  have ga : gaussianOrthantMass H t = A/Z := rfl
  have ap : 0<A := (div_pos_iff_of_pos_right zp).1 (ga ▸ (gaussianMass_pos_one H cp low t).1)
  have id (z) : K (u+z)=(1-q)*K z+q*K (h+z)+s := kernel_interp H u z q0
  have mix (z) : exp ((1-q)*K z+q*K (h+z)) = exp (-s)*exp (K (u+z)) := by
    rw [← Real.exp_add,id]; congr 1; ring
  have hu : Integrable (fun z => exp (K (u+z))) := ki.comp_add_left u
  have hh : Integrable (fun z => exp (K (h+z))) := ki.comp_add_left h
  have mi : Integrable (fun z => exp ((1-q)*K z+q*K (h+z))) μ := by
    simp_rw [mix]; exact hu.integrableOn.const_mul _
  have hz : (∫ z, exp (K (h+z)) ∂μ) ≤ Z :=
    (setIntegral_le_integral hh (ae_of_all _ (fun _ => (exp_pos _).le))).trans_eq
      (integral_add_left_eq_self (fun z => exp (K z)) h)
  have w := mixed_exp_integral μ K (fun z => K (h+z)) ap zp q0.le q1
      ki.integrableOn hh.integrableOn le_rfl hz mi
  simp_rw [mix] at w
  rw [integral_const_mul] at w
  have tr : (∫ z, exp (K (u+z)) ∂μ) = ∫ z in orthant (t+u), exp (K z) := by
    rw [orthant_translate u (t+u)]
    simp [μ]
  rw [tr] at w
  have posb := (gaussianMass_pos_one H cp low (t+u)).1
  have eq : (∫ z in orthant (t+u), exp (K z)) = gaussianOrthantMass H (t+u)*Z :=
    (div_mul_cancel₀ _ zp.ne').symm
  rw [eq] at w
  have lg := Real.log_le_log (mul_pos (exp_pos _) (mul_pos posb zp)) w
  rw [Real.log_mul (exp_pos _).ne' (mul_pos posb zp).ne',Real.log_exp,
    Real.log_mul posb.ne' zp.ne',Real.log_exp] at lg
  rw [ga,Real.log_div ap.ne' zp.ne']
  change _≤_+s
  linarith

/-- A lower bound for every Gaussian orthant mass. Integrating the density
over the unit cube with lower corner t gives explicit dimension dependence. -/
theorem gaussian_orthant_log_cost (H : Fin k → Fin k → ℝ) {c B T : ℝ}
    (cp : 0<c) (bn : 0≤B) (low : ∀ z, c*(∑i,(z i)^2) ≤ bil H z z)
    (high : ∀ z, bil H z z ≤ B*(∑i,(z i)^2)) (t : Vec k) (bound : ∀i, |t i|≤T) :
    -log (gaussianOrthantMass H t) ≤
      (k:ℝ)*(B*(1+T)^2/2+log (sqrt (π/(c/2)))) := by
  let A : Set (Vec k) := Set.univ.pi fun i => Icc (t i) (t i+1)
  let K := logKernel H
  have meas : MeasurableSet A := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have va : volume A = 1 := by
    unfold A; rw [volume_pi_pi]; simp [Real.volume_Icc]
  have vr : volume.real A = 1 := by simp [Measure.real,va]
  have ki := kernel_integrable H cp low
  let S := B*(k:ℝ)*(1+T)^2/2
  have coord (x : Vec k) (hx : x∈A) (i) : |x i| ≤ 1+T := by
    have hi := hx i (mem_univ _)
    have ht := abs_le.mp (bound i)
    change t i ≤ x i ∧ x i ≤ t i+1 at hi
    exact abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩
  have dom (x) (hx : x ∈ A) : exp (-S) ≤ exp (K x) := by
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      pow_le_pow_left₀ (abs_nonneg (x i)) (coord x hx i) 2)
    simp only [sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    apply exp_le_exp.mpr
    change -S≤ -bil H x x/2
    dsimp only [S]; linarith [high x,mul_le_mul_of_nonneg_left sum bn]
  have lower := setIntegral_ge_of_const_le meas (va ▸ ENNReal.one_ne_top) dom ki.integrableOn
  rw [vr,mul_one] at lower
  have inc : A ⊆ orthant t := fun x hx i => (hx i (mem_univ _)).1
  have m := setIntegral_mono_set (ki.integrableOn (s:=orthant t)) (ae_of_all _ (fun _=>(exp_pos _).le)) inc.eventuallyLE
  let Z := ∫ x, exp (K x)
  let N := ∫ x in orthant t, exp (K x)
  have nlow : exp (-S)≤N := lower.trans m
  have zp : 0<Z := (gaussian_normalizer H cp low).1
  have cs : 0<sqrt (π/(c/2)) := sqrt_pos.mpr (div_pos pi_pos (by linarith))
  have zl := log_le_log zp (gaussian_normalizer H cp low).2
  rw [Real.log_pow] at zl
  have nl := log_le_log (exp_pos _) nlow
  rw [Real.log_exp] at nl
  change -log (N/Z)≤_
  rw [Real.log_div ((exp_pos _).trans_le nlow).ne' zp.ne']
  dsimp only [S] at nl
  linarith

private theorem quadratic_neg (H : Fin k → Fin k → ℝ) (u : Vec k) :
    bil H (-u) (-u)=bil H u u := by simp [bil]

/-- Two-sided log-probability comparison using the reference mass at t only. -/
theorem gaussian_orthant_shift_log (H : Fin k → Fin k → ℝ) {c q L : ℝ} (cp : 0<c)
    (low : ∀ z, c*(∑i,(z i)^2) ≤ bil H z z) (t u : Vec k)
    (q0 : 0<q) (q1 : q≤1/2) (cost : -log (gaussianOrthantMass H t)≤L) :
    |log (gaussianOrthantMass H (t+u))-log (gaussianOrthantMass H t)| ≤
      2*q*L+bil H u u/q := by
  let a := log (gaussianOrthantMass H t)
  let b := log (gaussianOrthantMass H (t+u))
  let e := bil H u u
  have en : 0≤e := (mul_nonneg cp.le (Finset.sum_nonneg fun _ _=>sq_nonneg _)).trans (low u)
  have an : a≤0 := log_nonpos (gaussianMass_pos_one H cp low t).1.le (gaussianMass_pos_one H cp low t).2
  have ln : 0≤L := by change -a≤L at cost; linarith
  have pos : 0<1-q := by linarith
  have A := gaussian_orthant_shift_upper H cp low t u q0 (by linarith)
  have E := gaussian_orthant_shift_upper H cp low (t+u) (-u) q0 (by linarith)
  rw [add_neg_cancel_right,quadratic_neg] at E
  change b≤(1-q)*a+(1-q)/(2*q)*e at A
  change a≤(1-q)*b+(1-q)/(2*q)*e at E
  change -a≤L at cost
  have eqn : 0 ≤ e/q := div_nonneg en q0.le
  have ign : (1-q)/(2*q)*e ≤ e/q := by
    rw [show (1-q)/(2*q)*e=(1-q)*(e/q)/2 by ring]
    nlinarith only [eqn,mul_nonneg q0.le eqn]
  have lower : (1-q)*(a-b) ≤ q*L+(1-q)/(2*q)*e := by
    nlinarith only [E,mul_le_mul_of_nonneg_left cost q0.le]
  change |b-a|≤2*q*L+e/q
  apply abs_le.mpr
  constructor
  · have tw : q*L ≤ (1-q)*(2*q*L) := by
      nlinarith only [mul_nonneg (show 0≤1-2*q by linarith) (mul_nonneg q0.le ln)]
    have he : (1-q)/(2*q)*e ≤ (1-q)*(e/q) := by
      rw [show (1-q)/(2*q)*e=(1-q)*(e/q)/2 by ring]
      linarith only [mul_nonneg pos.le eqn]
    have l := lower.trans (add_le_add tw he)
    rw [← mul_add] at l
    linarith [(le_of_mul_le_mul_left l pos)]
  · nlinarith only [A,ign,mul_le_mul_of_nonneg_left cost q0.le,mul_nonneg q0.le ln]

/-- Relative probability form, with the factor at the unshifted threshold. -/
theorem gaussian_orthant_relative_of_log (H : Fin k→Fin k→ℝ) {c d : ℝ}
    (cp : 0<c) (low : ∀ z, c*(∑i,(z i)^2) ≤ bil H z z) (s t : Vec k)
    (hd : |log (gaussianOrthantMass H s)-log (gaussianOrthantMass H t)| ≤ d)
    (d1 : d≤1) :
    |gaussianOrthantMass H s-gaussianOrthantMass H t| ≤ 2*d*gaussianOrthantMass H t := by
  let a := gaussianOrthantMass H s
  let b := gaussianOrthantMass H t
  have ap : 0<a := (gaussianMass_pos_one H cp low s).1
  have bp : 0<b := (gaussianMass_pos_one H cp low t).1
  have e := Real.abs_exp_sub_one_le (hd.trans d1)
  change |exp (log a-log b)-1|≤_ at e
  rw [Real.exp_sub,Real.exp_log ap,Real.exp_log bp] at e
  have m := mul_le_mul_of_nonneg_right (e.trans (mul_le_mul_of_nonneg_left hd (by norm_num))) bp.le
  rw [← abs_of_pos bp,← abs_mul] at m
  convert m using 1
  · apply congrArg abs; change a-b=(a/|b|-1)*b; rw [abs_of_pos bp]; field_simp
  · rw [abs_of_pos bp]


/-- Coordinatewise threshold displacement. Both signs are allowed, with one
constant depending only on the spectral bounds of the precision matrix. -/
theorem gaussian_orthant_relative_shift (H : Fin k→Fin k→ℝ) {c B T h : ℝ}
    (cp : 0<c) (bn : 0≤B) (low : ∀ z, c*(∑i,(z i)^2) ≤ bil H z z)
    (high : ∀ z, bil H z z ≤ B*(∑i,(z i)^2)) (t u : Vec k)
    (tn : 0≤T) (hn : 0≤h) (tb : ∀i, |t i|≤T) (ub : ∀i, |u i|≤h)
    (small : h≤(1+T)/2) :
    let C := B+|log (sqrt (π/(c/2)))|+1
    let price := (k:ℝ)*(2*C+B)*h*(1+T)
    price≤1 →
      |gaussianOrthantMass H (t+u)-gaussianOrthantMass H t| ≤
        2*price*gaussianOrthantMass H t := by
  dsimp only
  let C := B+|log (sqrt (π/(c/2)))|+1
  let V := 1+T
  have v1 : 1≤V := by dsimp only [V]; linarith
  have vp : 0<V := lt_of_lt_of_le zero_lt_one v1
  have hs : h≤V/2 := small
  let price := (k:ℝ)*(2*C+B)*h*V
  change price≤1 → _
  intro p1
  by_cases h0 : h=0
  · have uz : u=0 := funext fun i => abs_nonpos_iff.mp (h0 ▸ ub i)
    simp [uz,h0]
  have hp := lt_of_le_of_ne hn (Ne.symm h0)
  let q := h/V
  have qp : 0<q := div_pos hp vp
  have qh : q≤1/2 := (div_le_iff₀ vp).2 (by linarith)
  have box := gaussian_orthant_log_cost H cp bn low high t tb
  have vv : 1≤V^2 := by nlinarith [sq_nonneg (V-1)]
  have lj := le_abs_self (log (sqrt (π/(c/2))))
  have cost : -log (gaussianOrthantMass H t)≤(k:ℝ)*C*V^2 := by
    apply box.trans; rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change B*V^2/2+log (sqrt (π/(c/2))) ≤ C*V^2
    dsimp only [C]
    nlinarith only [lj,mul_nonneg (abs_nonneg (log (sqrt (π/(c/2))))) (sub_nonneg.mpr vv),
      mul_nonneg bn (sq_nonneg V),vv]
  have power := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pow_le_pow_left₀ (abs_nonneg (u i)) (ub i) 2)
  simp only [sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at power
  have E := (high u).trans (mul_le_mul_of_nonneg_left power bn)
  apply gaussian_orthant_relative_of_log H cp low _ _ _ p1
  have bnd := gaussian_orthant_shift_log H cp low t u qp qh cost
  apply bnd.trans
  apply (add_le_add_left (div_le_div_of_nonneg_right E qp.le) _).trans_eq
  dsimp only [q,price]; field_simp; ring



end WildOrthantGeometry
end
