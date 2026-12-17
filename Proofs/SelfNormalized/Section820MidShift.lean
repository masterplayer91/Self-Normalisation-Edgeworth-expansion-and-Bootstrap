import SelfNormalized.Section820MidDef

/-! Shift bounds. Outside at most one exceptional row per retained
column the raw product lies strictly inside the refitted cutoff. -/
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

variable {n p:ℕ} {M κ K c b b₀ B Q H D:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}


theorem cut_shift {y z S d:ℝ} (inside:|z|≤S/2) (move:|y-z|≤d) :
    |cut S y-cut S z|≤d := by
  have sp:0≤S:=by linarith only [inside,abs_nonneg z]
  have za:|z|≤S:=by linarith
  by_cases h:|y|≤S
  · simpa [cut,h,za] using move
  · simp only [cut,h,za,if_true,if_false,zero_sub,abs_neg]
    linarith only [inside,lt_of_not_ge h,move,abs_sub_abs_le_abs_sub y z]

theorem shift_product {a b u v d:ℝ} (ha:|a-u|≤d) (hb:|b-v|≤d) :
    |a*b-u*v|≤d*(u^2+v^2+(2+d)) := by
  have dn := (abs_nonneg _).trans ha
  have al : |a|≤ |u|+d := by linarith only [abs_sub_abs_le_abs_sub a u,ha]
  have sq (x:ℝ) : |x|≤x^2+1:=by nlinarith only [sq_nonneg (|x|-1),sq_abs x,sq_nonneg x]
  rw [show a*b-u*v = a*(b-v)+(a-u)*v by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul al hb (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right ha (abs_nonneg v))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (sq u) dn,mul_le_mul_of_nonneg_left (sq v) dn]

theorem shift_product_row {a b u v S d h x y:ℝ} (sp:0≤S)
    (mx:|a-u|≤d) (my:|b-v|≤d) (ux:|x|≤h→|u|≤S/2) (vy:|y|≤h→|v|≤S/2) :
    |cut S a*cut S b-cut S u*cut S v| ≤
    d*((cut S u)^2+(cut S v)^2+(2+d)) + 2*S^2*(hit h x+hit h y) := by
  have dn := (abs_nonneg _).trans mx
  by_cases e : |x|≤h ∧ |y|≤h
  · refine (shift_product (cut_shift (ux e.1) mx) (cut_shift (vy e.2) my)).trans ?_
    simp [hit,not_lt.mpr e.1,not_lt.mpr e.2]
  have t : 1 ≤ hit h x+hit h y := by
    unfold hit; split_ifs <;> first | norm_num; done | exact False.elim (e ⟨le_of_not_gt (by assumption),le_of_not_gt (by assumption)⟩)
  have cap (u v:ℝ) : |cut S u * cut S v|≤S^2:=by
    rw [abs_mul,sq]
    exact mul_le_mul (abs_cut_cap sp _) (abs_cut_cap sp _) (abs_nonneg _) sp
  refine (abs_sub ..).trans ((add_le_add (cap a b) (cap u v)).trans ?_)
  exact le_add_of_nonneg_of_le (by positivity)
    ((show S^2+S^2=2*S^2 by ring).le.trans (le_mul_of_one_le_right (by positivity) t))

theorem shift_cube_row {a u S d h x:ℝ} (sp:0≤S)
    (mx:|a-u|≤d) (ux:|x|≤h→|u|≤S/2) :
    |cut S a|^3 ≤ 4*(|cut S u|^3+d^3)+S^3*hit h x := by
  have dn := (abs_nonneg _).trans mx
  by_cases e: |x|≤h
  · have b := cut_shift (ux e) mx
    have t : |cut S a|≤ |cut S u|+d :=by linarith only [b,abs_sub_abs_le_abs_sub (cut S a) (cut S u)]
    rw [hit,if_neg (not_lt.mpr e),mul_zero,add_zero]
    refine (pow_le_pow_left₀ (abs_nonneg _) t 3).trans ?_
    linarith only [mul_nonneg (sq_nonneg (|cut S u|-d)) (show 0≤|cut S u|+d by positivity)]
  rw [hit,if_pos (lt_of_not_ge e),mul_one]
  exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (abs_cut_cap sp _) 3)

theorem shift_pair [NeZero n] {a b u v x y : Vec n} {S d h Q:ℝ} (sp:0≤S)
    (mx:∀i,|a i-u i|≤d) (my:∀i,|b i-v i|≤d)
    (ux:∀i,|x i|≤h→|u i|≤S/2) (vy:∀i,|y i|≤h→|v i|≤S/2)
    (hx:(∑i,hit h (x i))≤2) (hy:(∑i,hit h (y i))≤2)
    (su:(∑i,(cut S (u i))^2)≤n*Q) (sv:(∑i,(cut S (v i))^2)≤n*Q) :
    |(∑i,cut S (a i)/√n*(cut S (b i)/√n)) - (∑i,cut S (u i)/√n*(cut S (v i)/√n))| ≤
      d*(2*Q+2+d)+8*(S^2/n) := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dn := (abs_nonneg _).trans (mx 0)
  simp only [div_mul_div_comm,←sq,sq_sqrt np.le,←sum_div,←sub_div,←sum_sub_distrib,abs_div,abs_of_pos np]
  rw [div_le_iff₀ np]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _=>shift_product_row sp
    (mx i) (my i) (ux i) (vy i)).trans ?_)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [add_mul, mul_assoc (8:ℝ),div_mul_cancel₀ _ np.ne']
  linarith only [mul_le_mul_of_nonneg_left su dn,mul_le_mul_of_nonneg_left sv dn,
    mul_le_mul_of_nonneg_left hx (sq_nonneg S),mul_le_mul_of_nonneg_left hy (sq_nonneg S)]

theorem shift_cube [NeZero n] {a u x : Vec n} {S d h:ℝ} (sp:0≤S)
    (mx:∀i,|a i-u i|≤d) (ux:∀i,|x i|≤h→|u i|≤S/2) (hx:(∑i,hit h (x i))≤2) :
    (∑i,|cut S (a i)/√n|^3) ≤
    4*((∑i,|cut S (u i)/√n|^3)+d^3/√n)+2*(S/√n)^3 := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sn:=sqrt_pos.mpr np
  simp only [abs_div,abs_of_pos sn,div_pow,←sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (sum_le_sum fun i _=>shift_cube_row sp (mx i) (ux i)).trans ?_
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hx (pow_nonneg sp 3))).trans_eq
    (by field_simp; rw [←sq_sqrt np.le,Real.sqrt_sq sn.le];ring)

end OrdinaryWildThreeHalves.EvenFit.One
end
