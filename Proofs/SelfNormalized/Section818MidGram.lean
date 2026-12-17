import SelfNormalized.Section818MidCompare
import SelfNormalized.Section818CoreDef
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}

def centerLoss (Q c:ℝ):=Q+(Q+c)^2*((40:ℝ)^8*exp 1)

theorem trim_mean [NeZero n] (x:Vec n) {lo mid z:ℝ} (cp:0<c) (dd:1≤D)
    (ret:¬omitted x lo mid (c*√n/√D) z) (emp:|(∑i,x i)/(n:ℝ)| ≤ Q*√D/√n):
    |(∑i,cut mid (x i))/(n:ℝ)| ≤ (Q+c)*√D/√n:=by
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:=zero_lt_one.trans_le dd
  have a:=(abs_sum_le_sum_abs ..).trans (retained_mid_residual _ (by positivity) ret)
  have b: |(∑i,(x i-cut mid (x i)))/(n:ℝ)| ≤ c*√D/√n:=by
    rw [abs_div,abs_of_pos pn]
    refine (div_le_div_of_nonneg_right a pn.le).trans ?_
    rw [div_le_div_iff₀ pn (sqrt_pos.mpr pn),div_mul_eq_mul_div,div_le_iff₀ (sqrt_pos.mpr dp)]
    rw [mul_assoc c,←sq,sq_sqrt pn.le,show c*√D*n*√D=c*n*(√D)^2 by ring,sq_sqrt dp.le]
    exact le_mul_of_one_le_right (by positivity) dd
  rw [sum_sub_distrib,sub_div] at b
  rw [add_mul,add_div]
  have w:=(abs_sub ((∑i,x i)/(n:ℝ)) ((∑i,x i)/(n:ℝ)-(∑i,cut mid (x i))/(n:ℝ))).trans (add_le_add emp b)
  rw [sub_sub_cancel] at w
  exact w

theorem constant_budget [NeZero n] [NeZero p] (kp:1≤k) (ku:k≤truncOrder (rate n p))
    (ru:rate n p≤1):
    (k:ℝ)*logSize n p^2/n ≤ (40:ℝ)^8*exp 1:=by
  have dh:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dh
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have r:0<rate n p:=by unfold rate;positivity
  have t:=truncation_budget r ru
  rw [rate_squared,←mul_div_assoc] at t
  have m:1≤(truncOrder (rate n p):ℝ):=by exact_mod_cast kp.trans ku
  exact (div_le_div_of_nonneg_right (mul_le_mul
    ((show (k:ℝ)≤truncOrder (rate n p) by exact_mod_cast ku).trans
      (le_self_pow₀ m (by decide))) (pow_le_pow_right₀ dh (by decide)) (by positivity)
      (by positivity)) pn.le).trans t

theorem mid_diagonal [NeZero n] [NeZero p] (kp:1≤k) (ku:k≤truncOrder (rate n p))
    (ru:rate n p≤1) (a b:ℝ) (ha:|a|≤Q*√(logSize n p)/√n)
    (hb:|b|≤Q*√(logSize n p)/√n):
    |a*b|≤Q^2*((40:ℝ)^8*exp 1)/(k*logSize n p):=by
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have pk:0<(k:ℝ):=by exact_mod_cast kp
  rw [abs_mul,le_div_iff₀ (by positivity)]
  have f:=mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine (mul_le_mul_of_nonneg_right f (by positivity)).trans ?_
  rw [←sq,div_pow,mul_pow,sq_sqrt dp.le,sq_sqrt (by positivity)]
  exact (show _= Q^2*((k:ℝ)*logSize n p^2/n) by ring).le.trans
    (mul_le_mul_of_nonneg_left (constant_budget kp ku ru) (sq_nonneg Q))


theorem mid_gram [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    {x:Rows n p} (g:GoodMid P c Q x) (cp:0<c) (qn:0≤Q)
    (J:Fin k→Fin p) (ret:∀j,x∉omittedColumn c (J j))
    (kp:1≤k) (ku:k≤truncOrder (rate n p)) (ru:rate n p≤1) (j l:Fin k):
    let D:=logSize n p
    let m:ℝ:=truncOrder (rate n p)
    let y:=middleRows (c*√n/(m*√D)) x
    |(raw J y - outer (av J y) - pop J P) j l| ≤ centerLoss Q c / (k*D):=by
  intro D m y
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pk:0<(k:ℝ):=by exact_mod_cast kp
  have mk:(k:ℝ)≤m:=by unfold m;exact_mod_cast ku
  have a(i:Fin k):|av J y i|≤(Q+c)*√D/√n:=
    trim_mean _ cp (logSize_ge_one n p) (ret i) (g.2.2 _ (ret i))
  have b:=mid_diagonal kp ku ru _ _ (a j) (a l)
  have u:|raw J y j l - pop J P j l|≤Q/(m*D):=by
    have w:=g.1 _ _ (ret j) (ret l)
    simp only [div_mul_div_comm,←sq,sq_sqrt pn.le,←sum_div] at w
    exact w
  simp only [Pi.sub_apply,outer]
  rw [sub_right_comm,centerLoss,add_div]
  exact (abs_sub ..).trans (add_le_add (u.trans
    (div_le_div_of_nonneg_left qn (by positivity) (mul_le_mul_of_nonneg_right mk dp.le))) b)

end OrdinaryWildThreeHalves.EvenFit
