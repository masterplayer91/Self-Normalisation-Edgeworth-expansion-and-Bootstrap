import EmpiricalHalfScatter
open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open Experiments Specification

/-- The Berry--Esseen numerator and the covariance perturbation of the row that
actually linearizes a fitted face under third moments. Quantities are considered
on the original law, before centering the transformed row. -/
theorem linearized_moments {p:ℕ}[NeZero p](P:RowLaw p){M h L:ℝ}(mom:momentBound P 3 M)
    (hp:0<h)(h1:h≤1)(lp:0≤L)(correction:Vec p→Vec p)(me:Measurable correction)
    (bound:∀w,‖correction w‖≤L*(1+‖w‖^2)):
    let z:=fun x=>mask h x-h • correction (mask h x)
    let J:=1+(p:ℝ)*M
    (Integrable (fun x=>‖z x‖^3) (P:Measure _) ∧
       (∫x,‖z x‖^3 ∂(P:Measure _))≤4*(1+L)^3*J) ∧
    (∀i j,|∫x,z x i*z x j-x i*x j ∂(P:Measure _)|≤
      h*(1+4*L+4*L^2)*J):=by
  intro z J
  let μ:=(P:Measure (Vec p))
  let W:=mask (p:=p) h
  have wm:Measurable W:=mask_meas h
  have zm:Measurable z:=wm.sub (measurable_const.smul (me.comp wm))
  obtain ⟨im,mb⟩:=sup_third P mom
  let fin:=fun x:Vec p=>1+‖x‖^3
  have iF:Integrable fin μ:=(integrable_const 1).add im
  have eF:(∫x,fin x ∂μ)≤J:=by dsimp only [fin,J];rw [integral_add (integrable_const 1) im,integral_const];simpa [μ] using add_le_add_left mb 1
  have rwmax(x):h*‖W x‖^2≤‖W x‖:=by
    have d:=(mask_small hp x).2.1
    nlinarith only [mul_le_mul_of_nonneg_right d (norm_nonneg (W x))]
  have hc(x):h*‖correction (W x)‖≤L*(1+‖W x‖):=by
    have sc:=mul_le_mul_of_nonneg_left (bound (W x)) hp.le
    nlinarith only [sc,mul_le_mul_of_nonneg_left h1 lp,mul_le_mul_of_nonneg_left (rwmax x) lp]
  have third(x:Vec p):‖z x‖^3≤(4*(1+L)^3)*fin x:=by
    have a:=norm_sub_le (W x) (h • correction (W x))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at a
    have b:=mul_le_mul_of_nonneg_left ((mask_small hp x).1) (show 0≤1+L by positivity)
    have v:‖z x‖≤(1+L)*(1+‖x‖):=by dsimp [z];nlinarith only [a,hc x,b]
    apply (pow_le_pow_left₀ (norm_nonneg _) v 3).trans
    rw [mul_pow]
    have ps:=(add_pow_le (by norm_num:0≤(1:ℝ)) (norm_nonneg x) 3)
    norm_num at ps
    dsimp [fin];nlinarith only [mul_le_mul_of_nonneg_left ps (by positivity:0≤(1+L)^3)]
  have iz:Integrable (fun x=>‖z x‖^3) μ:=(iF.const_mul _).mono' (zm.norm.pow_const (3:ℕ)).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)];exact third x)
  have it:=integral_mono iz (iF.const_mul _) third
  rw [integral_const_mul] at it
  refine ⟨⟨iz,it.trans (mul_le_mul_of_nonneg_left eF (by positivity))⟩,?_⟩
  intro i j
  let c:=h*(1+4*L+4*L^2)
  have cp:0≤c:=by dsimp [c];positivity
  have entry(w:Vec p)(t:Fin p):|w t|≤‖w‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w t
  have drift(x:Vec p):|z x i*z x j-x i*x j|≤c*fin x:=by
    let w:=W x;let u:=correction w;let s:=‖w‖
    have sp:0≤s:=norm_nonneg _
    have lin:s≤1+s^3:=by
      rcases le_total s 1 with lo|lo
      · linarith only [lo,pow_nonneg sp 3]
      · have b:=le_mul_of_one_le_right sp (one_le_pow₀ lo (n:=2));nlinarith only [b]
    have hsq:h*s^4≤s^3:=by nlinarith only [mul_le_mul_of_nonneg_right (mask_small hp x).2.1 (pow_nonneg sp 3)]
    have w3:s^3≤‖x‖^3:=pow_le_pow_left₀ sp (mask_small hp x).1 3
    have cross:‖w‖*‖u‖≤2*L*(1+s^3):=by
      have a:=mul_le_mul_of_nonneg_left (bound w) sp
      change s*‖u‖≤s*(L*(1+s^2)) at a
      change s*‖u‖≤_
      nlinarith only [a,mul_le_mul_of_nonneg_left lin lp,lp]
    have rule:h*‖u‖^2≤4*L^2*(1+s^3):=by
      have a:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (bound w) 2) hp.le
      have middle:h*s^2≤s:=rwmax x
      nlinarith only [a,mul_le_mul_of_nonneg_left hsq (sq_nonneg L),mul_le_mul_of_nonneg_left middle (sq_nonneg L),
        mul_le_mul_of_nonneg_left h1 (sq_nonneg L),mul_le_mul_of_nonneg_left lin (sq_nonneg L),sq_nonneg L,mul_nonneg (sq_nonneg L) (pow_nonneg sp 3)]
    have prod (a b:Vec p)(l k:Fin p):|a l*b k|≤‖a‖*‖b‖:=by rw [abs_mul];exact mul_le_mul (entry _ _) (entry _ _) (abs_nonneg _) (norm_nonneg _)
    have J' :z x i*z x j-x i*x j=(w i*w j-x i*x j)-h*(w i*u j+u i*w j)+h^2*(u i*u j):=by change (w i-h*u i)*(w j-h*u j)-x i*x j=_;ring
    rw [J'];apply (abs_add_le _ _).trans;apply (add_le_add_right (abs_sub _ _) _).trans
    rw [abs_mul h,abs_of_pos hp,abs_mul (h^2),abs_of_nonneg (sq_nonneg h)]
    have sqp:|u i*u j|≤‖u‖^2:=by simpa only [pow_two] using prod u u i j
    have pairs:|w i*u j+u i*w j|≤2*(‖w‖*‖u‖):=by
      apply (abs_add_le ..).trans
      nlinarith only [prod w u i j,prod u w i j]
    have cc:(1+s^3)≤fin x:=by dsimp [fin];linarith only [w3]
    have t:= (mask_small hp x).2.2.2 i j
    change |w i*w j-x i*x j|≤h*‖x‖^3 at t
    dsimp only [fin] at cc
    dsimp only [c,fin]
    nlinarith only [t,mul_le_mul_of_nonneg_left pairs hp.le,mul_le_mul_of_nonneg_left sqp (sq_nonneg h),
      mul_le_mul_of_nonneg_left cross hp.le,mul_le_mul_of_nonneg_left rule hp.le,
      mul_le_mul_of_nonneg_left cc (mul_nonneg hp.le lp),mul_le_mul_of_nonneg_left cc (mul_nonneg hp.le (sq_nonneg L)),hp.le]
  let f:=fun x:Vec p=>z x i*z x j-x i*x j
  have m:Measurable f:=by dsimp [f];fun_prop
  have d(x):‖f x‖≤c*fin x:=by simpa only [Real.norm_eq_abs] using drift x
  have int:Integrable f μ:=(iF.const_mul c).mono' m.aestronglyMeasurable (ae_of_all _ d)
  have b:=(norm_integral_le_integral_norm (μ:=μ) f).trans (integral_mono int.norm (iF.const_mul _) d)
  rw [Real.norm_eq_abs,integral_const_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_left eF cp)

end SelfNormalized.EmpiricalOrdinary
