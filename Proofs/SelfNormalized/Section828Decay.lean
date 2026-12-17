import SelfNormalized.Section828Nuisance

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1800000
variable {n p m : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

def highPower (p A k:ℕ):ℕ:=A+((A+k)*4)*Module.finrank ℝ (Moments p)+k
def ballSize (p:ℕ):ℝ:=volume.real (Metric.closedBall (0:Moments p) 1)
def highBill (p:ℕ) (D c:ℝ):ℝ:=D*(1+2*c)+D*ballSize p

omit [NeZero n] [NeZero p] in
theorem high_bill {A k:ℕ} {e F W:ℝ} (nn:1≤(n:ℝ)) (dn:0≤D)
    (cn:0≤c) (wf:W≤D) (en:0≤e) (fnn:0≤F) (cost:F≤(n:ℝ)^A)
    (eh:e≤D/((n:ℝ)^highPower p A k)):
    liftCharge p (n^(A+k)) e ((n:ℝ)^A) ((n:ℝ)^A) c W F ≤
    highBill p D c / (n:ℝ)^k:=by
  have np:0<(n:ℝ):=zero_lt_one.trans_le nn
  have bp:0≤ballSize p:=measureReal_nonneg
  rw [liftCharge, highBill,add_div (D*(1+2*c)),Nat.cast_pow,Measure.addHaar_real_closedBall' volume _ (by positivity)]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right wf (by positivity)).trans ?_
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have q:1≤(n:ℝ)^(A+k):=one_le_pow₀ nn
    calc
      _ = D*(1+2*c)*(n:ℝ)^(A+k):=by rw [pow_add];ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (by nlinarith only [q]) (by positivity)
  have g:0≤volume.real (Metric.closedBall (0:Moments p) 1):=measureReal_nonneg
  refine (mul_le_mul (mul_le_mul_of_nonneg_right cost (by positivity)) eh en
    (by positivity)).trans_eq ?_
  unfold highPower ballSize
  rw [pow_add (n:ℝ) (A+_ ) k,pow_add (n:ℝ) A (((A+k)*4)*_),pow_mul (n:ℝ) ((A+k)*4),pow_mul (n:ℝ) (A+k)]
  field_simp
  ring

omit [NeZero p] in
theorem high_decay {k:ℕ} (cp:0<c) (bound:(k:ℝ)*log n/c≤L):
    exp (-c*L)≤1/(n:ℝ)^k:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have e: -c*L ≤ -((k:ℝ)*log n):=by linarith only [(div_le_iff₀ cp).mp bound]
  refine (exp_le_exp.mpr e).trans_eq ?_
  rw [exp_neg,exp_nat_mul,exp_log np,one_div]
#print axioms high_bill
#print axioms high_decay

end SelfNormalized.TwoRunBounds.Pop
end
