import SelfNormalized.Section820OneSharper
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open SelfNormalized.WildCube (curve)
open Drop

/-- A double deletion is observed at its actual upper-tail event. The
same mark covers deletion on the original data and on the first resample,
including a tie at the cutoff. -/
theorem refit_deletion_refined {M₆ η b₀ b:ℝ} (wt:weightClass ν B)
    (mn:0≤M) (an:0≤M₆) (up:0<U) (ep:0<η) (bp:0<b) (bu:b≤1/2)
    (op:0<b₀) (ou:b₀≤1/2):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:ProbabilityMeasure (Vec p))(A:Matrix (Fin p) (Fin p) ℝ),
      Section811.dataClass6 P M κ U M₆ →
      (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
      ∀s:ℝ,curve A s∈Icc η (1-η) →
      Charge ((sample P n).prod (sample ν n)) (refitDrop ν b₀ b s) (C*((logSize n p^3/n)^2/logSize n p+(logSize n p^3/n)^3)):=by
  let a:=min b b₀
  let L:=Drop.stretch a B
  let T:=L^6*M₆
  let V:=(1+M)*(1+B^4)^2
  let d:=centralOffset U (η/2)
  let C:=centralDimension U (η/2)
  let E:=tripleConstant V d
  let K:=64+sixthConst T a*(C+|E|)
  have c1 : 1 ≤ C := centralDimension_one _ _
  have ap:0<a:=lt_min bp op
  have ptr:0≤T:=by unfold T;positivity
  have cc:0≤C+|E|:=by linarith [abs_nonneg E]
  have kp:64≤K:=le_add_of_nonneg_right (mul_nonneg
    (show 0≤sixthConst T a by unfold sixthConst;positivity) cc)
  refine ⟨K,by linarith,?_⟩
  intro n p _ _ P A data fac s central
  let D:=logSize n p
  let r:=rate n p
  have d1 : 1 ≤ D := logSize_ge_one n p
  have small : 1/4 ≤ r^2 → 1 ≤ K*((r^2)^2/D+(r^2)^3):=by
    intro big
    have f:=mul_le_mul kp (pow_le_pow_left₀ (by norm_num) big 3) (by norm_num) (by linarith)
    norm_num at f
    exact f.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by have dn:=zero_le_one.trans d1;positivity)) (by linarith))
  have ch:=charge_event (n:=n) P ν b₀ b s
  rw [←rate_squared]
  refine ⟨ch.meas,ch.nn,ch.int,ch.est.trans ?_⟩
  by_cases ru : rate n p≤1
  swap
  · exact measureReal_le_one.trans (small (by unfold r;nlinarith))
  by_cases hn : 4≤n
  swap
  · have ns:(n:ℝ)≤4:=by exact_mod_cast (show n≤4 by omega)
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    have big:1/4≤r^2:=by
      unfold r;rw [rate_squared,le_div_iff₀ np]
      linarith only [ns,one_le_pow₀ (n:=3) d1]
    exact measureReal_le_one.trans (small big)
  have pos:0≤price6 n p T a:=by unfold price6;positivity
  have scaled : price6 n p T a * D^2 * (C+|E|) ≤ K*((r^2)^2/D+(r^2)^3):=by
    refine (mul_le_mul_of_nonneg_right (sixth_price_refined ptr ap ru) cc).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num: (0:ℝ)≤64)) (by have dn:=zero_le_one.trans d1;positivity)
  refine le_trans ?_ scaled
  rw [mul_assoc]
  have m (v:ℝ) := marked_bound (v:=v) (s:=s) data wt ap (min_le_left b b₀) (min_le_right b b₀) bu ou ru
  by_cases big : C ≤ p
  · have lower := central_above_envelope P A data.1 fac up (half_pos ep) (Move.central_abs A ep central).1 big
    have dn:=centralOffset_nonneg U (η/2)
    have gt:0<lowerEnvelope p d := (envelope_mills_budget p dn).1
    have dom(z:ℝ)(h:s≤z):(lowerEnvelope p d)^2+2≤z^2:=by
      have y:=pow_le_pow_left₀ (sqrt_nonneg _) (lower.trans h) 2
      rw [sq_sqrt (by positivity)] at y;exact y
    refine (m _ dom).trans (mul_le_mul_of_nonneg_left ?_ pos)
    have vn:0≤V:=by unfold V;positivity
    refine (sum_le_sum (s:=univ) (fun j _=>triple_leave_two_le P ν data.1 wt
       (by omega:3≤n) gt j)).trans ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg p)]
    refine (max_le (triple_bound vn dn hn (by omega) ru)
      (triple_bound vn dn hn (by omega) ru)).trans ?_
    change E*D^2≤D^2*(C+|E|)
    rw [mul_comm E]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self E).trans (le_add_of_nonneg_left (by linarith : 0≤C))) (sq_nonneg _)
  · refine (m 0 (fun z _=>sq_nonneg z)).trans (mul_le_mul_of_nonneg_left ?_ pos)
    refine (sum_le_sum (s:=univ) (fun j _=>trivial_affine P ν n j)).trans ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact (le_of_not_ge big).trans ((le_add_of_nonneg_right (abs_nonneg E)).trans
      (le_mul_of_one_le_left cc (one_le_pow₀ d1)))
#print axioms refit_deletion_refined


end OrdinaryWildThreeHalves.EvenFit.One
