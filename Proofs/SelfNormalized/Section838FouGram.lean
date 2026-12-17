import SelfNormalized.Section838FouTrial
import SelfNormalized.Section838FouDesign
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit
open One.Refit (contour)
open WildOrthantGeometry (bil)
variable {n k p:ℕ}
theorem Kn:0≤K:=by unfold K tangentTaylorConstant;positivity
theorem e_non (v:Vec k):0≤energy v:=sum_nonneg fun _ _=>sq_nonneg _
def quad (a:Fin k→ℂ) (t:ℝ) (R:Table k) :=
  (∑ j,∑ l,a j*a l*(R j l:ℂ))/2 - ∑ j,a j*(t:ℂ)/2*(R j j:ℂ)

theorem qsub (a:Fin k→ℂ) (t:ℝ) (R S:Table k) :
    quad a t (R-S)=quad a t R-quad a t S := by
  simp only [quad,Pi.sub_apply,Complex.ofReal_sub,mul_sub,sum_sub_distrib];ring

theorem quad_limit (a:Fin k→ℂ) (t:ℝ) (R:Table k) {d:ℝ} (dn:0≤d)
    (b:∀i j, |R i j|≤d) :
    ‖quad a t R‖ ≤ tangentRadius a t ^ 2 * d := by
  let u:=∑j,‖a j‖
  have un:0≤u:=sum_nonneg fun _ _=>norm_nonneg _
  have l:‖∑j,∑l,a j*a l*(R j l:ℂ)‖≤u^2*d:=by
    refine (norm_sum_le ..).trans ?_
    unfold u;rw [sq,sum_mul,sum_mul];apply sum_le_sum;intro j _
    rw [mul_sum,sum_mul];refine (norm_sum_le ..).trans ?_
    apply sum_le_sum;intro l _
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (b j l) (by positivity)
  have v:‖∑j,a j*(t:ℂ)/2*(R j j:ℂ)‖≤(|t|/2*u)*d:=by
    refine (norm_sum_le ..).trans ?_
    unfold u;rw [mul_sum,sum_mul];apply sum_le_sum;intro j _
    rw [norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    norm_num only [Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (b j j) (show 0≤‖a j‖*|t|/2 by positivity)).trans_eq (by ring)
  unfold quad; refine (norm_sub_le ..).trans ?_
  rw [norm_div];norm_num only [Complex.norm_ofNat]
  let w:=|t|/2*u
  have wn:0≤w:=by unfold w;positivity
  have e:u^2/2+w≤(u+√w)^2:=by
    nlinarith [sq_sqrt wn,mul_nonneg un (Real.sqrt_nonneg w)]
  exact (add_le_add (div_le_div_of_nonneg_right l (by norm_num:(0:ℝ)≤2)) v).trans
    ((show _= (u^2/2+w)*d by dsimp [w];ring).le.trans (mul_le_mul_of_nonneg_right e dn))

theorem quad_sq (a:Fin k→ℂ) (t:ℝ) (R:Table k) :
    ‖quad a t R‖^2 ≤ tangentRadius a t ^ 4 * total R := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (quad_limit a t R (sqrt_nonneg _) (entry R)) 2).trans_eq ?_
  rw [mul_pow,sq_sqrt (total_nn _)];ring

theorem quad_outer (a:Fin k→ℂ) (t:ℝ) (v:Vec k) :
    ‖quad a t (outer v)‖ ≤ tangentRadius a t ^ 2 * energy v := by
  apply quad_limit _ _ _ (sum_nonneg fun _ _=>sq_nonneg _)
  intro i j
  have e(l:Fin k):v l^2≤energy v:=
    single_le_sum (f:=fun u=>v u^2) (fun _ _=>sq_nonneg _) (mem_univ l)
  unfold outer;rw [abs_mul]
  change |v i| * |v j| ≤ energy v
  nlinarith [e i,e j,sq_abs (v i),sq_abs (v j),sq_nonneg (|v i|-|v j|)]

theorem core_row (a:Fin k→ℂ) (t:ℝ) (y:Vec k) :
    core (linearWave a y) (quadraticWave a t y) = quad a t (outer y) := by
  dsimp [core,linearWave,quadraticWave,quad,outer]
  rw [sq,sum_mul]
  congr 1
  · congr 1;apply sum_congr rfl;intro j _
    rw [mul_sum];apply sum_congr rfl;intro l _
    push_cast;ring
  · apply sum_congr rfl;intro j _;push_cast;ring

theorem cross_center [NeZero n] (J:Fin k→Fin p) (x:Rows n p) (j l:Fin k) :
    (∑i,centeredDesign J x i j * centeredDesign J x i l)=
      (raw J x-outer (av J x)) j l := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have term(i:Fin n): centeredDesign J x i j * centeredDesign J x i l =
      (x i (J j)*x i (J l)-x i (J j)*av J x l-av J x j*x i (J l)+
         av J x j*av J x l)/n := by
    unfold centeredDesign av;rw [div_mul_div_comm,←sq,sq_sqrt np.le];ring
  simp only [term,←sum_div,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Pi.sub_apply,outer,raw,av]
  field_simp;ring

theorem sum_core [NeZero n] (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :
    (∑i,core (zRow a J x i) (dRow a t J x i)) =
      quad a t (raw J x) - quad a t (outer (av J x)) := by
  rw [←qsub]
  simp only [zRow,dRow,core_row,quad,outer,sum_sub_distrib,←sum_div]
  congr 1
  · congr 1; rw [sum_comm]
    apply sum_congr rfl;intro j _
    rw [sum_comm];apply sum_congr rfl;intro l _
    rw [←mul_sum,←Complex.ofReal_sum,cross_center]
  · rw [sum_comm];apply sum_congr rfl;intro j _
    rw [←mul_sum,←Complex.ofReal_sum,cross_center]

theorem fourth_nn (k:ℕ) (U:ℝ) : 0≤fourthCoef k U := by
  have :=Kn;unfold fourthCoef;positivity

theorem block_nn (J:Fin k→Fin p) (x:Rows n p):0≤blockFourth J x:=by
  unfold blockFourth;positivity

def gaussian (a:Fin k→ℂ) (t:ℝ) (R:Table k) :=
  Complex.exp (correction a t + quad a t R)
theorem gaussian_eq (a:Fin k→ℂ) (t:ℝ) (R:Table k) (diag:∀j,R j j=1) :
    gaussian a t R = Complex.exp ((∑j,∑l,a j*a l*(R j l:ℂ))/2) := by
  simp only [gaussian,correction,quad,diag,Complex.ofReal_one,mul_one];congr 1;ring


theorem fit_gaussian_real (θ : Vec k) (t : ℝ) (R : Table k)
    (diag : ∀ j, R j j = 1) :
    ‖Complex.exp (correction (contour θ 0) t)‖ * ‖Complex.exp (quad (contour θ 0) t R)‖ =
      exp (bil R θ θ/2) := by
  rw [← norm_mul, ← Complex.exp_add, ← gaussian, gaussian_eq _ _ _ diag]
  simp only [Complex.norm_exp, Complex.div_ofNat_re, Complex.re_sum, contour,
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
theorem small_total {R:Table k} {J:Fin k→Fin p} {x:Rows n p} {V:ℝ}
    (sm : width V R J x ≤ 1/16) : total (raw J x - R) ≤ 1 := by
  have f:=fourth_nn k V
  have d:=block_nn J x
  have e:=show 0≤energy (av J x) from sum_nonneg fun _ _=>sq_nonneg _
  have r:=total_nn (raw J x-R)
  unfold width at sm
  linarith only [sm,mul_nonneg (div_nonneg f (Nat.cast_nonneg n)) d,
    mul_nonneg (pow_nonneg (sq_nonneg V) 2) r,mul_nonneg (sq_nonneg V) e]


#print axioms fit_gram_real
end EvenFit
end OrdinaryWildThreeHalves
