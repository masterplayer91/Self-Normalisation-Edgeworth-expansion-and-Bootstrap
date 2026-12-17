import SelfNormalized.Section821Observed
import SelfNormalized.Section820GramStripHalf
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

def marks (n:ℕ) (H:Table p) (P:ProbabilityMeasure (Vec p)) (a:ℝ) (y:Vec p):=
  a*gramScore H P y/√(logSize n p)

theorem marks_score [NeZero p] [NeZero n] (data:dataClass P M κ U)
    (mn:0≤M) (gn:0≤G) (size:a^2*gramMass H^2≤G*logSize 1 p) :
    Score P (marks n H P a) (M*G):=by
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have z:=gram_score_charge data H
  have m:=gram_score_meas P H
  obtain ⟨i,c⟩:=centered_score data H
  unfold marks
  refine ⟨(measurable_const.mul m).div_const _,(i.const_mul a).div_const _,?_,?_⟩
  · rw [integral_div,integral_const_mul,c,mul_zero,zero_div]
  have j:=z.mul (show 0≤a^2/logSize n p by positivity)
  have eq(y:Vec p): (a * gramScore H P y / √(logSize n p))^2=
        (a^2/logSize n p)*(gramScore H P y)^2:=by
    rw [div_pow,mul_pow,sq_sqrt dp.le];ring
  simp_rw [eq]
  refine ⟨j.meas,j.nn,j.int,j.est.trans ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ dp]
  have w:=size.trans (mul_le_mul_of_nonneg_left (log_restrict (n:=n) p) gn)
  unfold gramMass at w
  linarith only [mul_le_mul_of_nonneg_left w mn]

theorem shift_eq [NeZero m] [NeZero n] [NeZero p] (x:Rows m p):
    shift n (marks n H P a) x = (m/n:ℝ)*a*contraction H (gramDiff P x):=by
  have dp:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p))
  have mp:0<(m:ℝ):=by exact_mod_cast NeZero.pos m
  rw [shift,apply_rowwise]
  unfold marks gramScore
  rw [←sum_div,←mul_sum]
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  generalize (∑i,contraction H (outer (x i)-pop id P))=y
  field_simp
  <;> ring

theorem shift_full [NeZero n] [NeZero p] (x:Rows n p):
    shift n (marks n H P a) x = a*contraction H (gramDiff P x):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  rw [shift_eq,div_self np.ne',one_mul]

theorem marks_tilt [NeZero m] [NeZero n] [NeZero p] (bal:n≤3*m) (sm:m≤n)
    (data:dataClass P M κ U) (mn:0≤M) (size:a^2*gramMass H^2≤G*logSize 1 p)
    {hi v S:ℝ} (hp:0≤hi) (acap:|v| *hi≤S) (cap:|v|≤S*√(logSize 1 p)/√n) (j:Fin p):
    Charge (tiltedRows P m v hi j)
      (fun x=>shift n (marks n H P a) x ^ 2)
      (varC M S S*G*((logSize 1 p)^2/n)):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dn:=logSize_ge_one 1 p
  have dp:=zero_lt_one.trans_le dn
  have e:=(gram_diff_tilt (n:=m) data H hp acap j).mul (sq_nonneg ((m/n:ℝ)*a))
  simp only [shift_eq,mul_pow ((m/n:ℝ)*a)]
  refine ⟨e.meas,e.nn,e.int,e.est.trans ?_⟩
  have ma:((m:ℝ)/n)^2≤1:=by
    have r:=(div_le_one np).mpr (show (m:ℝ)≤n by exact_mod_cast sm)
    simpa using pow_le_pow_left₀ (by positivity) r 2
  have vn:0≤varC M S S:=by unfold varC;positivity
  have a₀:=var_le (L:=S) bal mn dn cap
  rw [mul_pow]
  have b₀:=(mul_le_of_le_one_left (sq_nonneg a) ma)
  refine (mul_le_mul b₀ (mul_le_mul_of_nonneg_right a₀ (sq_nonneg _))
    (by unfold varianceCost;positivity) (sq_nonneg _)).trans ?_
  unfold gramMass at size
  calc
    _ = varC M S S*(logSize 1 p/n)*(a^2*(∑i,∑j,|H i j|)^2):=by ring
    _ ≤ varC M S S*(logSize 1 p/n)*(G*logSize 1 p):=mul_le_mul_of_nonneg_left size (by positivity)
    _ = _ := by ring

end OrdinaryWildThreeHalves.EvenFit.Moving
