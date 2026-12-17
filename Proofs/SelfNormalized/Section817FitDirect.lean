import SelfNormalized.Section817FitWindow

/-! For the exceptional-width branch keep the true multiplier product.
There is no Gaussian row factor in this damping inequality. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

theorem fit_true_product (wgt : weightClass ν B) (gap : ScalarGap ν c)
    (z d : Fin n → ℂ) (I : Finset (Fin n))
    (bd : ∀ i ∈ I, ∀ w : ℝ, |w| ≤ B → |tilt (z i) (d i) w| ≤ 2) :
    ‖∏ i, tangentWildFactor ν (z i) (d i)‖ ≤
      (∏ i, mg ν (z i) (d i)) *
        exp (-(exp (-4)*c)*(∑ i ∈ I, min 1 ((z i).im^2))) := by
  let f := fun i => -(exp (-4)*c)*min 1 ((z i).im^2)
  have b (i : Fin n) : ‖tangentWildFactor ν (z i) (d i)‖ ≤ mg ν (z i) (d i) *
      exp (if i ∈ I then f i else 0) := by
    by_cases h : i ∈ I
    · rw [if_pos h]; exact damped_factor wgt gap _ _ (bd i h)
    · rw [if_neg h,exp_zero,mul_one]; exact (tilt_price wgt _ _).2
  rw [norm_prod]
  refine (prod_le_prod (s:=univ) (fun _ _ => norm_nonneg _) (fun i _ => b i)).trans_eq ?_
  rw [prod_mul_distrib,←exp_sum,←sum_filter,filter_mem_eq_inter,Finset.univ_inter,mul_sum]

theorem fit_true_pair (wgt : weightClass ν B) (gap : ScalarGap ν c)
    (z d : Fin n → ℂ) (I : Finset (Fin n))
    (bd : ∀ i ∈ I, ∀ w : ℝ, |w| ≤ B → |(z i).re*w| + |(d i).re*w^2| ≤ 2) :
    ‖even (∏ i, tangentWildFactor ν (z i) (d i))
       (∏ i,tangentWildFactor ν (-z i) (d i))‖ ≤
      ((∏ i,mg ν (z i) (d i)) + (∏ i,mg ν (-z i) (d i)))/2 *
        exp (-(exp (-4)*c)*(∑ i ∈ I, min 1 ((z i).im^2))) := by
  have h := fit_true_product wgt gap z d I (fun i hi w hw =>
    (abs_sub ..).trans (bd i hi w hw))
  have l := fit_true_product wgt gap (fun i => -z i) d I (fun i hi w hw => by
    refine (abs_sub ..).trans ?_
    simpa only [Complex.neg_re,neg_mul,abs_neg] using bd i hi w hw)
  simp only [Complex.neg_im,neg_sq] at l
  rw [even,norm_div,Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_right ((norm_add_le ..).trans
    (add_le_add h l)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem fit_real_tangent {z d : ℂ} (hz : z.im = 0) (hd : d.im = 0) :
    tangentWildFactor ν z d = (mg ν z d : ℂ) := by
  unfold tangentWildFactor mg
  rw [←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with w
  rw [Complex.ofReal_exp]
  congr 1
  apply Complex.ext <;> simp [tilt, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hz, hd]; ring

theorem fit_wave_real (ν : ProbabilityMeasure ℝ) (θ y : Vec k)
    (J : Fin k → Fin p) (x : Rows n p) (t : ℝ) :
    let z := zRow (contour θ y) J x
    let d := dRow (contour θ y) t J x
    ‖wave ν (contour θ 0) t J x‖ =
      ((∏ i,mg ν (z i) (d i)) + (∏ i,mg ν (-z i) (d i)))/2 := by
  intro z d
  let a := contour θ 0
  let u := zRow a J x
  let v := dRow a t J x
  have hz (i : Fin n) : (u i).im = 0 := by
    rw [proj_eq θ 0 J x i |>.2]
    simp [project]
  have hd (i : Fin n) : (v i).im = 0 := by
    simp [a,v,dRow,quadraticWave,contour,waveArgument,Complex.im_sum,Complex.mul_re,
      Complex.mul_im,←Complex.ofReal_pow,Complex.div_ofNat_im]
  have eq (i : Fin n) : (u i).re = (z i).re :=
    (proj_eq θ 0 J x i).1.trans (proj_eq θ y J x i).1.symm
  have ed (i : Fin n) : (v i).re = (d i).re := by
    simp [a,v,d,dRow,quadraticWave,contour,waveArgument,Complex.re_sum,Complex.mul_re,
      Complex.mul_im,←Complex.ofReal_pow,Complex.div_ofNat_re]
  have e₁ (i) : tangentWildFactor ν (u i) (v i) = (mg ν (z i) (d i) : ℂ) := by
    rw [fit_real_tangent (hz i) (hd i)];simp only [mg,tilt,eq,ed]
  have e₂ (i) : tangentWildFactor ν (-u i) (v i) = (mg ν (-z i) (d i) : ℂ) := by
    rw [fit_real_tangent (by simp [hz]) (hd i)];simp only [mg,tilt,Complex.neg_re,eq,ed]
  have mn (b r : ℂ) : 0 ≤ mg ν b r := integral_nonneg fun _ => exp_nonneg _
  change ‖even (∏ i,tangentWildFactor ν (u i) (v i)) (∏ i,tangentWildFactor ν (-u i) (v i))‖ = _
  simp only [even,e₁,e₂,←Complex.ofReal_prod,←Complex.ofReal_add,norm_div,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  rw [abs_of_nonneg (add_nonneg (prod_nonneg fun _ _ => mn ..) (prod_nonneg fun _ _ => mn ..))]

/-- Real damping at every imaginary frequency using the actual fitted
moment generating function. Valid regardless of the fourth-order width. -/
theorem fit_direct (wgt : weightClass ν B) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k → Fin p) (x : Rows n p) (θ y : Vec k) (t : ℝ)
    {I : Finset (Fin n)} {T : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (th : energy θ ≤ (T/2)^2) (ts : |t| ≤ T/2) :
    ‖tangentCF ν (contour θ y) t J x‖ ≤
      ‖tangentCF ν (contour θ 0) t J x‖ *
      exp (-(exp (-4)*c)*(κ/8*min (T^2) (energy y))) := by
  have a := fit_true_pair wgt gap (zRow (contour θ y) J x) (dRow (contour θ y) t J x) I
    (fun _ hi w hw => cap_at_real g tp hi w hw θ y t th ts)
  rw [←fit_wave_real ν θ y J x t] at a
  simp_rw [(fun i => (proj_eq θ y J x i).2)] at a
  rw [tangent_eq,tangent_eq,norm_mul,norm_mul,correction_eq,mul_assoc]
  refine mul_le_mul_of_nonneg_left (a.trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (contract_energy g tp y) (by have := exp_pos (-4:ℝ); nlinarith))) (norm_nonneg _)


/-- The Gaussian Gram derivative can be charged completely on a
large-width block. -/
theorem fit_response_large {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (bn : 0 ≤ B) (kp : 0 < κ)
    (J : Fin k ↪ Fin p) (x : Rows n p) (θ y : Vec k) (t : ℝ) (T : ℝ) {H : ℝ}
    (hH : 1 ≤ H) (eh : energy θ ≤ k*H^2) (sh : |t| ≤ H)
    (lg : 1/16 ≤ width (fitV k B H) (pop J P) J x) :
    ‖response (contour θ y) t (pop J P) J x‖ ≤
      exp (bil (pop J P) θ θ/2) * (33 * width (fitV k B H) (pop J P) J x *
        ((1+energy y)^6 * fade c κ T y)) := by
  let R := pop J P
  let a := contour θ y
  let V := fitV k B H
  let W := width V R J x
  let r := 1+energy y
  have rl : 1 ≤ r := le_add_of_nonneg_right (e_non y)
  have t0 := rad_pos a t
  have rb : tangentRadius a t ≤ V*r := (le_mul_of_one_le_left t0
    (by linarith : 1 ≤ B+1)).trans (fit_radius_scaled θ y t bn hH eh sh)
  have q := (quad_sq a t (raw J x - R)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 rb 4) (total_nn _))
  have aux : (V*r)^4 * total (raw J x-R) ≤ width (V*r) R J x := by
    have bp := block_nn J x
    have hp := fourth_nn k (V*r)
    have fn : 0 ≤ fourthCoef k (V*r)/n*blockFourth J x := by positivity
    have tn := total_nn (raw J x-R)
    have en := mul_nonneg (sq_nonneg (V*r)) (e_non (av J x))
    unfold width
    exact (show ∀ a b l s : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ l^2*s →
        l^4*b ≤ a + (2+16*l^4)*b + 16*l^2*s from by
        intro a b l s m n q
        linarith only [m,n,q,mul_nonneg (show 0 ≤ l^4 by positivity) n]) _ _ _ _ fn tn en
  have w := q.trans (aux.trans (fit_width_scale R J x rl V))
  have lo : 1/16 ≤ r^6*W := lg.trans (le_mul_of_one_le_left (width_nn ..) (one_le_pow₀ rl))
  have size : ‖1+quad a t (raw J x-R)‖ ≤ 33 * (r^6*W) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_one]
    change ‖quad a t (raw J x-R)‖^2 ≤ r^6*W at w
    exact (show ∀ x y : ℝ, x^2 ≤ y → 1/16 ≤ y → 1+x ≤ 33*y from by
      intro x y b l; nlinarith [sq_nonneg (x-1/2)]) _ _ w lo
  have ga : ‖gaussian a t R‖ ≤ exp (bil R θ θ/2)*fade c κ T y := by
    rw [gaussian,Complex.exp_add,norm_mul,correction_eq,
      ←fit_gaussian_real θ t R (pop_diag data J),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Complex.norm_exp,Complex.norm_exp,fade,←exp_add,pop_phase]
    apply exp_le_exp.mpr
    have low : κ*energy y ≤ bil R y y := (population_block_spectrum P data J y).1
    have q1 := mul_le_mul (min_le_left (1/2:ℝ) (exp (-4)*c)) (mul_le_mul_of_nonneg_left
      (min_le_right (T^2) (energy y)) (show 0 ≤ κ/8 by positivity))
      (mul_nonneg (by positivity) (le_min (sq_nonneg _) (e_non y))) (by norm_num)
    unfold decay
    linarith only [q1,low,mul_nonneg kp.le (e_non y)]
  rw [response,norm_mul]
  exact (mul_le_mul ga size (norm_nonneg _) (by unfold fade; positivity)).trans_eq
    (by unfold r W V R; ring)

/-- Large-width deficit at a frequency. Only the first term requires
additional control of the actual multiplier moment generating function. -/
theorem fit_large {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (θ y : Vec k) (t : ℝ) {I : Finset (Fin n)} {T H : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (th : energy θ ≤ (T/2)^2) (ts : |t| ≤ T/2)
    (hH : 1 ≤ H) (eh : energy θ ≤ k*H^2) (sh : |t| ≤ H)
    (lg : 1/16 ≤ width (fitV k B H) (pop J P) J x) :
    ‖tangentCF ν (contour θ y) t J x - response (contour θ y) t (pop J P) J x‖ ≤
      ‖tangentCF ν (contour θ 0) t J x‖ *
        exp (-(exp (-4)*c)*(κ/8*min (T^2) (energy y))) +
      exp (bil (pop J P) θ θ/2) * (33 * width (fitV k B H) (pop J P) J x *
        ((1+energy y)^6 * fade c κ T y)) :=
  (norm_sub_le ..).trans (add_le_add (fit_direct wgt cp gap J x θ y t g tp th ts)
    (fit_response_large (c:=c) data bn kp J x θ y t T hH eh sh lg))

end OrdinaryWildThreeHalves.EvenFit
end
