import SelfNormalized.Section822OneMiddle
import SelfNormalized.Section822OneMean
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge


def deletionPrice4 (M c:ℝ):=deletionConstant M c + exp (256*(bootstrapNumeral+1)*M)

theorem deletionPrice4_pos (mn:0≤M) (cp:0<c):0<deletionPrice4 M c:=by
  unfold deletionPrice4 deletionConstant;positivity

/-- A sharper marginal deletion bound. The exponential method is used
only on the bounded middle part. Neither tail is exponentially integrable
by assumption. -/
theorem omitted_sharp4 {α:Type} [MeasurableSpace α] [NeZero n] [NeZero p]
    (P:ProbabilityMeasure α) (X:α→ℝ) (xm:Measurable X) (cp:0<c) (cu:c≤1/2)
    (small:rate n p≤deletionRadius4 M c) (fi:Integrable (fun x=>X x^4) (P:Measure α))
    (fourth:(∫x,X x^4 ∂(P:Measure α))≤M):
    let D:=logSize n p
    let m:ℝ:=truncOrder (rate n p)
    (sample P n).real {x|omitted (fun i=>X (x i))
      (c*√(n:ℝ)/(m*D)) (c*√(n:ℝ)/(m*√D)) (c*√(n:ℝ)/√D) (1/(m*D))}≤
      deletionPrice4 M c*(D^2/n):=by
  have ru:rate n p≤1:=small.trans (min_le_left ..)
  let D := logSize n p
  let r := rate n p
  let m : ℝ := truncOrder r
  have D1 : 1≤D := logSize_ge_one n p
  have Dp : 0<D := by linarith
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have rp : 0<r := div_pos (Real.rpow_pos_of_pos Dp _) (sqrt_pos.mpr np)
  have Kcap := truncation_budget rp ru
  have m1 : 1≤m := by
    have y1 : 1≤log (exp 1/r) := by
      rw [Real.log_div (exp_pos _).ne' rp.ne',Real.log_exp]
      linarith [Real.log_nonpos rp.le ru]
    have h : (1:ℕ) ≤ truncOrder r := Nat.one_le_ceil_iff.mpr (by linarith)
    change (1:ℝ) ≤ (truncOrder r:ℝ)
    exact_mod_cast h
  have mp : 0<m := by linarith
  have Mn : 0≤M := (integral_nonneg (μ:=(P : Measure α))
    (f:=fun x : α => (X x)^4) (fun _ => by positivity)).trans fourth
  have cap : (c*√(n:ℝ)/(m*√D))^2/(n:ℝ) ≤ (1/(m*D))/4 := by
    rw [div_pow,mul_pow,mul_pow,sq_sqrt Dp.le,sq_sqrt np.le]
    have e : c^2*(n:ℝ)/(m^2*D)/(n:ℝ) = c^2/(m^2*D) := by field_simp; ring
    rw [e]
    have b : 4*c^2 ≤ m := by nlinarith [mul_nonneg cp.le (sub_nonneg.mpr cu)]
    rw [div_div]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (mul_nonneg mp.le Dp.le) (sub_nonneg.mpr b)]
  let T := c*√(n:ℝ)/(m*√D)
  have d := column_deletion_probability P n hn X xm
    M 1 (c*√(n:ℝ)/(m*D)) T (c*√(n:ℝ)/√D) (by positivity) (by positivity)
    (by dsimp only [T]; positivity) (by positivity) (cap.trans (by
      have md:=one_le_mul_of_one_le_of_one_le m1 D1
      linarith [one_div_le_one_div_of_le zero_lt_one md])) fi fourth
  have smaller : ((n:ℝ)*((n-1:ℕ):ℝ)/2)*(M/T^4)^2 ≤
      ((n:ℝ)^2/2)*(M/T^4)^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have b : ((n-1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 1
    nlinarith [mul_nonneg np.le (sub_nonneg.mpr b)]
  have rr : r^2=D^3/(n:ℝ) := rate_squared
  rw [rr] at Kcap

  have algebra:=scaled_deletion_price4 D1 np m1 cp Mn Kcap
  have pay:=d.trans ((add_le_add_right (add_le_add_left smaller _) _).trans algebra)
  let L:=log ((n:ℝ)/D^2)
  have ds:D^2/(n:ℝ)≤D^3/n:=div_le_div_of_nonneg_right (pow_le_pow_right₀ D1 (by norm_num)) np.le
  have ll:0≤L:=by
    apply log_nonneg
    rw [one_le_div (by positivity:0<D^2)]
    apply (div_le_one np).mp
    rw [←rr] at ds
    exact ds.trans (pow_le_one₀ rp.le ru)
  have el:exp L=(n:ℝ)/D^2:=exp_log (by positivity)
  have var:=log_variance_budget Dp np mp Mn ll el
    ((mul_le_mul_of_nonneg_left ds (show 0≤m^8 by positivity)).trans Kcap)
  have mid:=middle4 P hn X xm M (1/(m*D)) (c*√(n:ℝ)/(m*D)) T (by positivity)
    (by positivity) cap fi fourth ll (by positivity:0≤2*L*m*D) (by field_simp <;> ring)
    (mean_budget4 Mn cp small) var
  rw [el,div_div_eq_mul_div,mul_div_assoc (exp _)] at mid
  let s:=c*√(n:ℝ)/(m*D)
  let u:=c*√(n:ℝ)/√D
  let S:={x:Fin n→α|omitted (fun i=>X (x i)) s T u 1}
  let V:={x:Fin n→α|1/(m*D) ≤ ∑i,middle n s T (X (x i))}
  have sub:{x:Fin n→α|omitted (fun i=>X (x i)) s T u (1/(m*D))}⊆S∪V:=by
    rintro x (h|h|h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr h.le
  change _≤deletionPrice4 M c*(D^2/n)
  rw [deletionPrice4,add_mul]
  exact (measureReal_mono sub).trans ((measureReal_union_le S V).trans (add_le_add pay mid))

end OrdinaryWildThreeHalves.EvenFit.One
