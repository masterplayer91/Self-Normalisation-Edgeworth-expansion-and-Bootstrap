import TruncatedScatter
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift
variable {p:ℕ}
def form (B:Fin p→Fin p→ℝ)(v:V p):ℝ:=∑j,∑l,v j*B j l*v l
def lin (a v:V p):ℝ:=∑j,v j*a j
def energy (v:V p):ℝ:=∑j,(v j)^2
theorem l1_sq (v:V p):(∑i,|v i|)^2≤p*energy v:=by
  have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin p)) (fun _=>(1:ℝ)) (fun i=>|v i|)
  simpa only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs,energy] using h

theorem form_dev (B R:Fin p→Fin p→ℝ)(v:V p){e:ℝ}(ep:0≤e)(close:∀j l,|B j l-R j l|≤e):
    |form B v-form R v|≤(p:ℝ)*e*energy v:=by
  rw [show form B v-form R v=∑j,∑l,v j*(B j l-R j l)*v l by simp [form,mul_sub,sub_mul,sum_sub_distrib]]
  let L:=∑j,|v j|
  apply (abs_sum_le_sum_abs _ _).trans
  have term (j:Fin p):|∑l,v j*(B j l-R j l)*v l|≤abs (v j)*e*L:=by
    apply (abs_sum_le_sum_abs ..).trans
    rw [Finset.mul_sum];apply sum_le_sum;intro l _
    rw [abs_mul,abs_mul];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (close j l) (abs_nonneg _)) (abs_nonneg _)
  apply (sum_le_sum (s:=univ) (fun j _=>term j)).trans
  rw [←sum_mul,←sum_mul]
  change L*e*L≤_
  have b:=mul_le_mul_of_nonneg_left (l1_sq v) ep
  change e*L^2≤_ at b;linarith only [b]

theorem lin_dev (a v:V p){e:ℝ}(ep:0≤e)(small:∀j,|a j|≤e):
    (lin a v)^2≤e^2*((p:ℝ)*energy v):=by
  have h:|lin a v|≤(∑j,|v j|)*e:=by
    apply (abs_sum_le_sum_abs ..).trans
    rw [sum_mul];apply sum_le_sum;intro j _
    rw [abs_mul];exact mul_le_mul_of_nonneg_left (small j) (abs_nonneg _)
  have q:=pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,mul_comm _ (e^2)] at q
  exact q.trans (mul_le_mul_of_nonneg_left (l1_sq v) (sq_nonneg _))

theorem normalized_form (B R:Fin p→Fin p→ℝ)(a:V p)
    {κ e w:ℝ}(spec:∀v:V p,κ*energy v≤form R v)(ep:0≤e)(es:e≤1/2)(absorb:6*(p:ℝ)*e≤κ)
    (wp:1/2≤w)(wu:w≤1)(close:∀j l,|B j l-R j l|≤e)(small:∀j,|a j|≤e):
    ∀v:V p,κ/2*energy v≤form B v/w-(lin a v/w)^2:=by
  intro v
  have non:0≤energy v:=sum_nonneg (fun j _=>sq_nonneg _)
  have low:(κ-p*e)*energy v≤form B v:=by
    have h:=(abs_le.mp (form_dev B R v ep close)).1
    linarith only [h,spec v]
  have pos:0≤form B v:=(mul_nonneg (by nlinarith only [absorb,mul_nonneg (Nat.cast_nonneg p) ep]) non).trans low
  have wpos:0<w:=by linarith
  have bigger:form B v≤form B v/w:=(le_div_iff₀ wpos).mpr (mul_le_of_le_one_right pos wu)
  have ah:=lin_dev a v ep small
  have pen:(lin a v/w)^2≤ (4*e^2)*(p*energy v):=by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos wpos)]
    have sqw:1≤4*w^2:=by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) wp]
    have h:=mul_le_mul_of_nonneg_left sqw (show 0≤e^2*((p:ℝ)*energy v) by positivity)
    nlinarith only [ah,h]
  have q:4*e^2≤2*e:=by nlinarith only [mul_nonneg ep (sub_nonneg.mpr es)]
  have acc:3*p*e*energy v≤κ/2*energy v:=mul_le_mul_of_nonneg_right (by linarith only [absorb]) non
  have err:=mul_le_mul_of_nonneg_right q (mul_nonneg (Nat.cast_nonneg p) non)
  linarith only [low,bigger,pen,acc,err]

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.normalized_form
