import SelfNormalized.Section819OnePrice
import SelfNormalized.Section819OneUniform
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open SelfNormalized.WildCube (curve)
open Section811.Bridge
variable {b η D M₆:ℝ}

def omittedConstant (M U B η M₆ b:ℝ):=
  let V := (1+M)*(1+B^4)
  let C := centralDimension U (η/2)
  let E := planeEnvelopeConstant V (centralOffset U (η/2))
  16+sixthConst M₆ b*(C+|E|)

theorem omittedConstant_pos (h:0≤M₆) (bp:0<b) (M U B η:ℝ) :
    0<omittedConstant M U B η M₆ b:=by
  have c1:=zero_lt_one.trans_le (centralDimension_one U (η/2))
  unfold omittedConstant sixthConst
  dsimp only;positivity

theorem missed_charge_sixth [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:Section811.dataClass6 P M κ U M₆) (wgt:weightClass ν B)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (mn:0≤M) (up:0<U) (ep:0<η) (an:0≤M₆) (bp:0<b) (bu:b≤1/2)
    {s:ℝ} (central:curve A s∈Icc η (1-η)):
    Charge (sample P n) (missed ν b s) (omittedConstant M U B η M₆ b * (rate n p^2)^2):=by
  let V := (1+M)*(1+B^4)
  let d := centralOffset U (η/2)
  let C := centralDimension U (η/2)
  let E := planeEnvelopeConstant V d
  let D := logSize n p
  let r := rate n p
  let K := omittedConstant M U B η M₆ b
  have c1 : 1 ≤ C := centralDimension_one _ _
  have d1 : 1 ≤ D := logSize_ge_one n p
  have d2 : 0 ≤ D := zero_le_one.trans d1
  have cc:0≤C+|E|:=by linarith [abs_nonneg E]
  have kp:16≤K:=le_add_of_nonneg_right (mul_nonneg
    (show 0≤sixthConst M₆ b by unfold sixthConst;positivity) cc)
  have small : 1/4 ≤ r^2 → 1 ≤ K*(r^2)^2:=by
    intro big
    have f:=mul_le_mul kp (pow_le_pow_left₀ (by norm_num) big 2) (by norm_num) (by linarith)
    norm_num at f
    exact f
  have ch:=missed_charge (n:=n) P ν b s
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
  have pos:0≤price6 n p M₆ b:=by unfold price6;positivity
  have scaled : price6 n p M₆ b * D^2 * (C+|E|) ≤ K*(r^2)^2:=by
    refine (mul_le_mul_of_nonneg_right (sixth_price an bp ru) cc).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num: (0:ℝ)≤16)) (sq_nonneg _)
  refine le_trans ?_ scaled
  by_cases big : C ≤ p
  · have lower := central_above_envelope P A data.1 fac up (half_pos ep) (Move.central_abs A ep central).1 big
    have dn:=centralOffset_nonneg U (η/2)
    have gt:0<lowerEnvelope p d := (envelope_mills_budget p dn).1
    have h:=ordinary_winners_from_price P ν data.1 wgt (by omega : 3≤n) gt pos
      (discarded_ordinary_winners6 P ν data bp bu ru ((lowerEnvelope p d)^2+2))
    apply le_trans _ (h.trans ?_)
    · apply measureReal_mono
      rintro z ⟨j,om,gt'⟩
      refine ⟨j,om,?_⟩
      rw [min_self] at gt'
      have y:=pow_le_pow_left₀ (sqrt_nonneg _) (lower.trans gt') 2
      rw [sq_sqrt (by positivity)] at y;exact y
      exact measure_ne_top _ _
    have vn:0≤V:=by unfold V;positivity
    rw [mul_assoc (price6 ..),mul_max_of_nonneg _ _ (Nat.cast_nonneg p)]
    apply mul_le_mul_of_nonneg_left _ pos
    refine (max_le (plane_envelope_sum vn dn hn (by omega) ru)
      (plane_envelope_sum vn dn hn (by omega) ru)).trans ?_
    have sd:√D≤D:=Real.sqrt_le_iff.mpr ⟨d2,by nlinarith⟩
    change E*D*√D≤D^2*(C+|E|)
    rw [mul_assoc E,mul_comm E,sq]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self E).trans (le_add_of_nonneg_left (by linarith : 0≤C)))
      (mul_nonneg d2 (sqrt_nonneg _))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sd d2) cc)
  · have a:=discarded_ordinary_winners6 P ν data bp bu ru (0:ℝ)
    refine le_trans ?_ (a.trans ?_)
    · exact measureReal_mono (fun z ⟨j,m,_⟩=>⟨j,m,sq_nonneg _⟩)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ pos
    refine (sum_le_sum (g:=fun _=> (1:ℝ)) ?_).trans ?_
    · intro i _
      unfold affineLeaveTwoTail
      apply Finset.sup'_le
      intro I _
      split_ifs
      · exact measureReal_le_one
      · exact zero_le_one
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact (le_of_not_ge big).trans ((le_add_of_nonneg_right (abs_nonneg E)).trans
      (le_mul_of_one_le_left cc (one_le_pow₀ d1)))

end OrdinaryWildThreeHalves.EvenFit.One
