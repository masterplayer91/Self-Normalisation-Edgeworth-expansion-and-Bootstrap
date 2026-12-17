import SelfNormalized.Section838FouRelative
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit
variable {n k p:ℕ}
def size {k:ℕ} (x:Vec k):ℝ:=sqrt (energy x)
theorem sum_two_fourth (x y:ℝ):(x+y)^4≤8*(x^4+y^4):=by
  have cert:=mul_nonneg (sq_nonneg (x-y)) (show 0≤5*(x+y)^2+2*x^2+2*y^2 by positivity)
  linarith only [cert]
def tangentRadius {k:ℕ} (a:Fin k→ℂ) (t:ℝ):ℝ:=
  (∑j,‖a j‖)+sqrt (|t|/2*(∑j,‖a j‖))


theorem sum_sq (y:Vec k) : (∑j,y j)^2 ≤ (k:ℝ)*(∑j,y j^2) := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq univ (fun _:Fin k=>(1:ℝ)) y)

theorem sum_four (y:Vec k) : (∑j,y j^2)^2 ≤ (k:ℝ)*(∑j,y j^4) := by
  rw [show (∑j,y j^4)=(∑j,(y j^2)^2) by apply sum_congr rfl;intros;ring]
  exact sum_sq (fun j=>y j^2)

theorem size_four (y:Vec k) : (size y)^4 ≤ (k:ℝ)*(∑j,y j^4) := by
  have sy:(size y)^2=∑j,y j^2:=sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)
  rw [show (size y)^4=((size y)^2)^2 by ring,sy]
  exact sum_four y

theorem centered_fourth [NeZero n] (y:Vec n) :
    (∑i,((y i-(∑h,y h)/n)/√(n:ℝ))^4) ≤ 16*(∑i,y i^4)/(n:ℝ)^2 := by
  let m:=(∑h,y h)/(n:ℝ)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have a:=pow_le_pow_left₀ (sq_nonneg _) (sum_sq y) 2
  rw [mul_pow] at a
  have b:=a.trans (mul_le_mul_of_nonneg_left (sum_four y) (sq_nonneg _))
  have m4:(n:ℝ)*m^4≤∑i,y i^4:=by
    unfold m;rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
    exact le_trans (by ring_nf;exact le_rfl : _≤n*(((∑j,y j)^2)^2))
      ((mul_le_mul_of_nonneg_left b np.le).trans_eq (by ring))
  have s:=sum_le_sum (s:=univ) fun i _=>sum_two_fourth (y i) (-m)
  simp only [←sub_eq_add_neg,show (-m)^4=m^4 by ring,←mul_sum,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  have q:(√(n:ℝ))^4=(n:ℝ)^2:=by rw [show (√(n:ℝ))^4=((√(n:ℝ))^2)^2 by ring,sq_sqrt np.le]
  simp only [div_pow,q,←sum_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change (∑i,(y i-m)^4)≤_
  linarith only [s,m4]

theorem design_fourth [NeZero n] (J:Fin k→Fin p) (x:Rows n p) :
    (∑ i,(size (centeredDesign J x i))^4) ≤ 16*(k:ℝ)*blockFourth J x/n := by
  refine (sum_le_sum (s:=univ) (fun i _=>size_four (centeredDesign J x i))).trans ?_
  rw [←mul_sum,sum_comm]
  have a:=sum_le_sum (s:=univ) fun j _=>centered_fourth (fun i=>x i (J j))
  simp only [←sum_div,←mul_sum] at a
  exact (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k : (0:ℝ)≤k)).trans_eq
    (by unfold blockFourth;ring)

theorem design_second [NeZero n] (J:Fin k→Fin p) (x:Rows n p) :
    (∑i,(size (centeredDesign J x i))^2) ≤
    (∑j,(∑i,x i (J j)^2)/(n:ℝ)) := by
  have sy(y:Vec k):(size y)^2=∑j,y j^2:=sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  simp only [sy,centeredDesign,div_pow,sq_sqrt np.le]
  rw [sum_comm]
  apply sum_le_sum;intro j _
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ np.le
  let a:=∑h,x h (J j)
  have h: (∑i,(x i (J j)-a/n)^2) = (∑i,x i (J j)^2)-a^2/n := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold a; field_simp;ring
  exact h.le.trans (sub_le_self _ (by positivity))
theorem total_nn (R:Table k) : 0≤total R:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _

theorem entry (R:Table k) (i j:Fin k): |R i j| ≤ √(total R) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,sq_sqrt (total_nn _)]
  exact (single_le_sum (f:=fun l=>R i l^2) (fun _ _=>sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f:=fun h=>∑l,R h l^2) (fun _ _=>sum_nonneg fun _ _=>sq_nonneg _) (mem_univ i))
theorem design_trace [NeZero n] (J:Fin k→Fin p) (x:Rows n p) (R:Table k)
    (diag:∀j,R j j=1) (small:total (raw J x - R) ≤ 1) :
    (∑i,(size (centeredDesign J x i))^2) ≤ 2*(k:ℝ) := by
  refine (design_second J x).trans ?_
  have e(j): (∑i,x i (J j)^2)/(n:ℝ) ≤ 2 := by
    have h:= (entry (raw J x - R) j j).trans (sqrt_le_sqrt small)
    simp only [Pi.sub_apply,diag,raw,Real.sqrt_one,←sq] at h
    linarith [(abs_le.mp h).2]
  simpa [mul_comm] using sum_le_sum (s:=univ) (fun j _=>e j)
theorem rad_pos (a:Fin k→ℂ) (t:ℝ):0≤tangentRadius a t:=by
  unfold tangentRadius; positivity

namespace One.Refit
def contour (θ y:Vec k) : Fin k→ℂ := fun j=>(θ j:ℂ)+(y j:ℂ)*Complex.I

variable {B:ℝ}
theorem fit_abs_sum (θ : Vec k) {H : ℝ} (hH : 0 ≤ H)
    (bound : energy θ ≤ k*H^2) : (∑ j, |θ j|) ≤ k*H := by
  refine (sq_le_sq₀ (by positivity) (by positivity : 0 ≤ (k : ℝ)*H)).mp ?_
  have s := sum_sq (fun j => |θ j|)
  simp only [sq_abs] at s
  exact s.trans ((mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (k:ℝ))).trans_eq (by ring))

theorem fit_radius (θ y : Vec k) (t : ℝ) {H : ℝ} (hH : 1 ≤ H)
    (th : energy θ ≤ k*H^2) (ts : |t| ≤ H) :
    tangentRadius (contour θ y) t ≤ 6 * (1+k) * H * (1+energy y) := by
  let m := ∑ j, ‖contour θ y j‖
  have mn : 0 ≤ m := sum_nonneg fun _ _ => norm_nonneg _
  have en:0≤energy y:=sum_nonneg fun _ _=>sq_nonneg _
  have hn : 0 ≤ H := by linarith
  have ms : m ≤ k*H + k + energy y := by
    have term (j : Fin k) : ‖contour θ y j‖ ≤ |θ j| + (1+y j^2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [sq_abs (y j),sq_nonneg (|y j| - 1/2)]
    have h := sum_le_sum (s:=univ) (fun j _ => term j)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    unfold energy
    linarith only [h, fit_abs_sum θ hn th]
  have sq : √(|t|/2*m) ≤ |t|+m := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (|t|-m),mul_nonneg (abs_nonneg t) mn]
  change m+√(|t|/2*m) ≤ _
  have kn : 0 ≤ (k:ℝ) := by positivity
  linarith only [ms, ts, sq, hn, mul_le_mul_of_nonneg_left hH kn,
    mul_nonneg (mul_nonneg kn hn) en, mul_le_mul_of_nonneg_right hH en, en,kn]

theorem fit_radius_scaled (θ y : Vec k) (t : ℝ) (bn : 0 ≤ B) {H : ℝ} (hH : 1 ≤ H)
    (th : energy θ ≤ k*H^2) (ts : |t| ≤ H) :
    (B+1)*tangentRadius (contour θ y) t ≤ fitV k B H * (1+energy y) :=
  (mul_le_mul_of_nonneg_left (fit_radius θ y t hH th ts)
    (by positivity : 0 ≤ B+1)).trans_eq (by unfold fitV;ring)


end One.Refit
end EvenFit
end OrdinaryWildThreeHalves
