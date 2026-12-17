import Theorem43SingleCurvature

/-!
On the real contour, the product of the row-wise maxima has a
deterministic Gaussian bound wherever the existing fourth-order width
is small. No multiplier symmetry or matching fourth moments are used.
-/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

theorem fit_real_factor {z d : ℂ} (hz : z.im = 0) (hd : d.im = 0) :
    mg ν z d ≤ ‖tangentWildFactor ν z d‖ := by
  have e : tangentWildFactor ν z d = ((mg ν z d) : ℂ) := by
    unfold tangentWildFactor mg
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with w
    rw [Complex.ofReal_exp]
    congr 1
    apply Complex.ext <;> simp [tilt, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hz, hd] <;> ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact le_abs_self _

theorem fit_mag (wgt : weightClass ν B) (bn : 0 ≤ B) {z d : ℂ}
    (hz : z.im = 0) (hd : d.im = 0) :
    let r := (B+1)*radius z d
    mag ν z d ≤ ‖G z d‖ + mag ν z d * (K*r^4 + K*r^3) := by
  intro r
  have g : ‖G z d‖ = exp (z.re^2 / 2 - d.re) := by
    simp [G, core, Complex.norm_exp, sq, Complex.mul_re, Complex.div_ofNat_re, hz]
  have hp : ‖tangentWildFactor ν z d‖ ≤ mag ν z d :=
    (tilt_price wgt z d).2.trans ((le_max_left ..).trans (le_max_left ..))
  have hm : ‖tangentWildFactor ν (-z) d‖ ≤ mag ν z d :=
    (tilt_price wgt (-z) d).2.trans ((le_max_right ..).trans (le_max_left ..))
  obtain ⟨he,ho⟩ := relative wgt bn z d hp hm (g.le.trans (le_max_right ..))
  let u := tangentWildFactor ν z d
  let v := tangentWildFactor ν (-z) d
  have h : ‖even u v‖ + ‖odd u v‖ ≤ ‖G z d‖ + mag ν z d * (K*r^4 + K*r^3) := by
    have q := norm_sub_norm_le (even u v) (G z d)
    unfold u v at q ⊢
    unfold r
    linarith only [q,he,ho]
  apply max_le
  · apply max_le
    · refine (fit_real_factor hz hd).trans (le_trans ?_ h)
      change ‖u‖ ≤ _
      exact (congrArg norm (show u = even u v + odd u v by unfold even odd; ring)).le.trans
        (norm_add_le ..)
    · refine (fit_real_factor (by simp [hz]) hd).trans (le_trans ?_ h)
      change ‖v‖ ≤ _
      exact (congrArg norm (show v = even u v - odd u v by unfold even odd; ring)).le.trans
        (norm_sub_le ..)
  · have := mag_pos ν z d
    have := Kn
    have rn := rnon z d
    rw [← g]
    exact le_add_of_nonneg_right (by unfold r; positivity)

theorem fit_product {ι : Type*} (S : Finset ι) (g m e : ι → ℝ)
    (gn : ∀ i, 0 ≤ g i) (gm : ∀ i, g i ≤ m i) (en : ∀ i, 0 ≤ e i)
    (b : ∀ i, m i ≤ g i + m i * e i) :
    (∏ i ∈ S, m i) ≤ (∏ i ∈ S, g i) + (∏ i ∈ S, m i) * (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have mn := fun j => (gn j).trans (gm j)
    have a := mul_le_mul_of_nonneg_right (b i) (prod_nonneg (s:=S) fun j _ => gn j)
    have d := mul_le_mul_of_nonneg_left (prod_le_prod (s:=S) (fun j _ => gn j)
      (fun j _ => gm j)) (mul_nonneg (mn i) (en i))
    linarith only [mul_le_mul_of_nonneg_left ih (mn i),a,d]

theorem fit_scale (wgt : weightClass ν B) (bn : 0 ≤ B) (z d : Fin n → ℂ)
    (hz : ∀ i, (z i).im = 0) (hd : ∀ i, (d i).im = 0)
    (sm : let r := fun i => (B+1)*radius (z i) (d i)
          (K + K^2 * (∑ i, r i^2)) * (∑ i, r i^4) ≤ 1/16) :
    (∏ i, mag ν (z i) (d i)) ≤ 2 * ‖Complex.exp (∑ i, core (z i) (d i))‖ := by
  let r := fun i => (B+1)*radius (z i) (d i)
  let m := fun i => mag ν (z i) (d i)
  let g := fun i => ‖G (z i) (d i)‖
  have rn (i) : 0 ≤ r i := mul_nonneg (by positivity) (rnon ..)
  have gm (i) : g i ≤ m i := by
    have h : g i = exp ((z i).re^2 / 2 - (d i).re) := by
      simp [g, G, core, Complex.norm_exp, sq, Complex.mul_re, Complex.div_ofNat_re, hz]
    exact h.le.trans (le_max_right ..)
  have kn := Kn
  have b := fit_product univ g m (fun i => K*r i^4 + K*r i^3) (fun i => norm_nonneg _) gm
    (fun i => by have := rn i; positivity) (fun i => fit_mag wgt bn (hz i) (hd i))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at b
  change (K + K^2 * (∑ i, r i^2)) * (∑ i, r i^4) ≤ 1/16 at sm
  have aux : K * (∑ i, r i^4) + (K * (∑ i, r i^3))^2 ≤ 1/16 := by
    linarith only [sm, mul_le_mul_of_nonneg_left (square_cube r) (sq_nonneg K)]
  have four : 0 ≤ K * (∑ i,r i^4) := by positivity
  have lim : K * (∑ i,r i^4) + K * (∑ i,r i^3) ≤ 1/2 := by
    nlinarith only [four, aux, sq_nonneg (K*(∑ i,r i^3)-1/2)]
  have h := mul_le_mul_of_nonneg_left lim
    (prod_nonneg (s:=univ) fun i _ => (norm_nonneg _).trans (gm i))
  rw [Complex.exp_sum, norm_prod]
  change (∏ i,m i) ≤ 2 * (∏ i, g i)
  linarith only [b,h]

theorem fit_budget [NeZero n] (bn : 0 ≤ B) (a : Fin k → ℂ) (t : ℝ) (R : Table k)
    (diag : ∀ j, R j j = 1) (J : Fin k → Fin p) (x : Rows n p) {V : ℝ}
    (bound : (B+1)*tangentRadius a t ≤ V) (sm : width V R J x ≤ 1/16) :
    let r := fun i => (B+1)*radius (zRow a J x i) (dRow a t J x i)
    (K + K^2 * (∑ i, r i^2)) * (∑ i, r i^4) ≤ 1/16 := by
  intro r
  have hp := fourth_nn k V
  have bp := block_nn J x
  have fn : 0 ≤ fourthCoef k V/n*blockFourth J x := by positivity
  have tn := total_nn (raw J x-R)
  have an := e_non (av J x)
  unfold width at sm
  have s0 : total (raw J x-R) ≤ 1 := by
    linarith only [sm,fn,tn,mul_nonneg (sq_nonneg V) an,mul_nonneg (pow_nonneg (sq_nonneg V) 2) tn]
  let y := centeredDesign J x
  have rp(i) : 0 ≤ r i := mul_nonneg (by positivity) (rnon ..)
  have hl(i) : r i ≤ V*size (y i) := by
    refine (mul_le_mul_of_nonneg_left (tangent_radius_bound a t (y i))
      (show 0 ≤ B+1 by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right bound (sqrt_nonneg _)
  have s (j : ℕ) : (∑i,r i^j) ≤ V^j * (∑i,(size (y i))^j) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => (pow_le_pow_left₀ (rp i) (hl i) j).trans_eq (mul_pow ..)
  have s₂ : (∑i,r i^2) ≤ V^2*(2*k) :=
    (s 2).trans (mul_le_mul_of_nonneg_left (design_trace J x R diag s0) (sq_nonneg _))
  have s₄ : (∑i,r i^4) ≤ V^4*(16*k*blockFourth J x/n) :=
    (s 4).trans (mul_le_mul_of_nonneg_left (design_fourth J x) (by positivity))
  have := Kn
  refine le_trans (b := fourthCoef k V/n*blockFourth J x) ?_ ?_
  · exact (mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left s₂ (sq_nonneg _)) _) s₄
      (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq (by unfold fourthCoef;ring)
  · exact (le_add_of_nonneg_right (by positivity)).trans
      ((le_add_of_nonneg_right (by positivity)).trans sm)

theorem fit_gaussian_real (θ : Vec k) (t : ℝ) (R : Table k)
    (diag : ∀ j, R j j = 1) :
    ‖Complex.exp (correction (contour θ 0) t)‖ * ‖Complex.exp (quad (contour θ 0) t R)‖ =
      exp (bil R θ θ/2) := by
  rw [← norm_mul, ← Complex.exp_add, ← gaussian, gaussian_eq _ _ _ diag]
  simp only [Complex.norm_exp, Complex.div_ofNat_re, Complex.re_sum, contour, waveArgument,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Pi.zero_apply, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    zero_add, add_zero, sub_zero, bil]
  congr 2
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

theorem fit_gram_real [NeZero n] (a : Fin k → ℂ) (t : ℝ) (R : Table k)
    (J : Fin k → Fin p) (x : Rows n p) {V : ℝ}
    (bound : tangentRadius a t ≤ V) (sm : width V R J x ≤ 1/16) :
    ‖Complex.exp (∑ i, core (zRow a J x i) (dRow a t J x i))‖ ≤
    exp 1 * ‖Complex.exp (quad a t R)‖ := by
  have hp := fourth_nn k V
  have bp := block_nn J x
  have fn : 0 ≤ fourthCoef k V/n*blockFourth J x := by positivity
  have tn := total_nn (raw J x-R)
  have an := e_non (av J x)
  have e := mul_nonneg (sq_nonneg V) an
  have f := mul_nonneg (show 0 ≤ V^4 by positivity) tn
  unfold width at sm
  have x1 := (quad_sq a t (raw J x - R)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rad_pos _ _) bound 4) tn)
  rw [qsub] at x1
  have x2 := (quad_outer a t (av J x)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rad_pos _ _) bound 2) an)
  have m : ‖quad a t (raw J x) - quad a t R‖ ≤ 1/2 := by
    nlinarith only [sm,x1,tn,fn,e]
  have s := (Complex.re_le_norm _).trans m
  have w := (abs_le.mp ((Complex.abs_re_le_norm _).trans x2)).1
  rw [sum_core, Complex.norm_exp, Complex.norm_exp, ← exp_add]
  simp only [Complex.sub_re] at s ⊢
  apply exp_le_exp.mpr
  linarith only [s,w,f,sm,tn,fn]

/-- Uniform elimination of the product of row-wise real tilt envelopes.
The same width bounds the failure indicator via 16 times its value. -/
theorem fit_levelMass [NeZero n] (wgt : weightClass ν B) (bn : 0 ≤ B)
    (θ : Vec k) (t : ℝ) (R : Table k) (diag : ∀ j, R j j = 1)
    (J : Fin k → Fin p) (x : Rows n p) {V : ℝ}
    (bound : (B+1)*tangentRadius (contour θ 0) t ≤ V)
    (sm : width V R J x ≤ 1/16) :
    levelMass ν θ t R J x ≤ 2 * exp 1 * exp (bil R θ θ/2) := by
  let a := contour θ 0
  have hz (i : Fin n) : (zRow a J x i).im = 0 := by
    rw [proj_eq θ 0 J x i |>.2]
    simp [project]
  have hd (i : Fin n) : (dRow a t J x i).im = 0 := by
    simp [a, dRow, quadraticWave, contour, waveArgument, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, ← Complex.ofReal_pow, Complex.div_ofNat_im]
  have bb := (le_mul_of_one_le_left (rad_pos _ _) (by linarith : 1 ≤ B+1)).trans bound
  have r := fit_scale wgt bn _ _ hz hd (fit_budget bn a t R diag J x bound sm)
  have m : mass ν θ t R J x ≤ 2 * exp 1 * ‖Complex.exp (quad a t R)‖ := by
    apply max_le
    · exact r.trans ((mul_le_mul_of_nonneg_left (fit_gram_real a t R J x bb sm)
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)])
  rw [←fit_gaussian_real θ t R diag]
  exact (mul_le_mul_of_nonneg_left m (norm_nonneg _)).trans_eq (by unfold a;ring)

end OrdinaryWildThreeHalves.EvenFit
end
