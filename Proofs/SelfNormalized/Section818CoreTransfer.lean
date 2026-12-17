import SelfNormalized.Section818CoreDef
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n p:ℕ} {M κ K c:ℝ} {P:ProbabilityMeasure (Vec p)}

theorem mid_point_product {lo mid:ℝ} (lm:lo≤mid) (x y:ℝ) (n:ℕ):
    |cut mid x*cut mid y - cut lo x*cut lo y|/n ≤
      middle n lo mid x + middle n lo mid y :=by
  by_cases hx:|x|≤lo
  · have hh:=hx.trans lm
    by_cases hy:|y|≤lo
    · simp [cut,middle,hx,hh,hy,hy.trans lm,not_lt.mpr hx,not_lt.mpr hy]
    have yl:=lt_of_not_ge hy
    by_cases yy:|y|≤mid
    · simp only [cut,middle,hx,hh,hy,yy,not_lt.mpr hx,yl,if_true,if_false,zero_add,
        and_true,false_and,mul_zero,sub_zero,abs_mul]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right (hx.trans yl.le) (abs_nonneg _)).trans_eq
        (by rw [←sq,sq_abs])
    · simp [cut,middle,hx,hh,hy,yy,not_lt.mpr hx]
  have xl:=lt_of_not_ge hx
  by_cases hy:|y|≤lo
  · have yy:=hy.trans lm
    by_cases hh:|x|≤mid
    · simp only [cut,middle,hx,hh,hy,yy,not_lt.mpr hy,xl,if_true,if_false,add_zero,
        and_true,false_and,zero_mul,sub_zero,abs_mul]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left (hy.trans xl.le) (abs_nonneg _)).trans_eq
        (by rw [←sq,sq_abs])
    · simp [cut,middle,hx,hh,hy,yy,not_lt.mpr hy]
  have yl:=lt_of_not_ge hy
  by_cases hh:|x|≤mid <;> by_cases yy:|y|≤mid <;>
    simp [cut,middle,hx,hh,hy,yy,xl,yl] <;> try positivity
  rw [abs_mul,←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]

theorem mid_transfer_product [NeZero n] {lo mid h:ℝ} (lm:lo≤mid)
    (x y:Vec n) (hx:(∑i,middle n lo mid (x i))≤h) (hy:(∑i,middle n lo mid (y i))≤h):
    |(∑i,cut mid (x i)/√n*(cut mid (y i)/√n))-
      (∑i,cut lo (x i)*cut lo (y i))/(n:ℝ)| ≤ h+h:=by
  have id(i):cut mid (x i)/√n*(cut mid (y i)/√n)=
      (cut mid (x i)*cut mid (y i))/(n:ℝ):=by
    rw [div_mul_div_comm,←sq,sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [id]
  rw [←sum_div,←sub_div,←sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
  apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)).trans
  rw [sum_div]
  apply (sum_le_sum (s:=univ) fun i _=>mid_point_product lm (x i) (y i) n).trans
  rw [sum_add_distrib];exact add_le_add hx hy

theorem mid_transfer_cube [NeZero n] {lo mid h:ℝ} (lp:0<lo) (lm:lo≤mid)
    (x:Vec n) (hx:(∑i,middle n lo mid (x i))≤h):
    (∑i,|cut mid (x i)/√n|^3) ≤
      (∑i,|cut lo (x i)/√n|^3) + mid/√n*h:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sp:=sqrt_pos.mpr np
  have mp:=lp.trans_le lm
  have point (i:Fin n):|cut mid (x i)/√n|^3≤
      |cut lo (x i)/√n|^3+mid/√n*middle n lo mid (x i):=by
    by_cases hl:|x i|≤lo
    · simp [cut,middle,hl,hl.trans lm,not_lt.mpr hl]
    by_cases hm:|x i|≤mid
    · simp only [cut,middle,hm,hl,lt_of_not_ge hl,and_self,if_true,if_false,zero_div,
        abs_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,zero_add]
      rw [pow_succ',sq_abs,div_pow,sq_sqrt np.le,abs_div,abs_of_pos sp]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm sp.le) (by positivity)
    · simp [cut,middle,hm,hl]
  apply (sum_le_sum (s:=univ) fun i _=>point i).trans
  rw [sum_add_distrib,←mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by positivity))

end OrdinaryWildThreeHalves.EvenFit
