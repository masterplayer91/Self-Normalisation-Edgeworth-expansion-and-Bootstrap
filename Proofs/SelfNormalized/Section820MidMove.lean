import SelfNormalized.Section820MidGate
import SelfNormalized.Section820MidShift
import SelfNormalized.Section820BandRaw

/-! Transfer the raw-product estimates to the actual centered multiplier
sample on the common retained coordinates. -/
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

variable {n p:ℕ} {M κ K c b b₀ B Q H D:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}

variable {V R:ℝ}

def movedConstant (R Q:ℝ) :=
  max (8+Q+R*uniformOrderConstant*(2*(1+Q)+2+R))
    (max (4*(Q+R^3*uniformOrderConstant)+2) (Q+R))

theorem moved_pos {R Q:ℝ} (rn:0≤R) (qp:0<Q) : 0<movedConstant R Q :=
  (add_pos_of_pos_of_nonneg qp rn).trans_le ((le_max_right ..).trans (le_max_right ..))

theorem move_scale [NeZero n] [NeZero p] (bp:0<b) (bu:b≤1)
    (rn:0≤R) (qn:0≤Q) (ru:rate n p≤1):
    let D:=logSize n p
    let m:ℝ:=truncOrder (rate n p)
    let q:=√D/√n
    let d:=R*q
    let a:=m*D
    let S:=m^2*(√D)^3
    1≤a ∧ d*(2*(1+Q)+2+d)+8*(1/a)+Q/a ≤ movedConstant R Q/a ∧
    4*(Q/S + d^3/√n)+2*(1/S) ≤ movedConstant R Q/S ∧
    Q*√D/√n+d≤movedConstant R Q*√D/√n := by
  intro D m q d a S
  obtain ⟨m1,_,_,_,us,_⟩:=midScale (n:=n) (p:=p) bp bu ru
  have d1:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le d1
  have sp:=sqrt_pos.mpr dp
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sn:=sqrt_pos.mpr np
  have mp:0<m:=zero_lt_one.trans_le m1
  have a1:1≤a:=one_le_mul_of_one_le_of_one_le m1 d1
  have ap:=zero_lt_one.trans_le a1
  have Spos:0<S:=by unfold S; positivity
  have qn₀:0≤q:=by unfold q;positivity
  have q1:q≤1:=by
    refine (le_mul_of_one_le_left qn₀ d1).trans ?_
    unfold q;rw [←mul_div_assoc];exact (rate_sqrt_form (n:=n) (p:=p)).symm.le.trans ru
  have du:d≤R:=mul_le_of_le_one_right rn q1
  have dn:0≤d:=mul_nonneg rn qn₀
  have u:q*a≤uniformOrderConstant:=by
    have h:=le_mul_of_one_le_left (mul_nonneg qn₀ ap.le) m1
    refine h.trans (le_trans ?_ us)
    change m*(q*a)≤S/√n
    unfold S a q;rw [pow_succ (√D) 2,sq_sqrt dp.le];exact le_of_eq (by ring)
  have da:d*a ≤ R*uniformOrderConstant := by
    unfold d;rw [mul_assoc];exact mul_le_mul_of_nonneg_left u rn
  refine ⟨a1,?_,?_,?_⟩
  · apply (le_div_iff₀ ap).mpr
    refine le_trans ?_ (le_max_left ..)
    rw [add_mul,add_mul,div_mul_cancel₀ _ ap.ne',mul_assoc (8:ℝ),div_mul_cancel₀ _ ap.ne']
    linarith only [mul_le_mul da (add_le_add_left du (2*(1+Q)+2)) (by positivity)
      (by unfold uniformOrderConstant; positivity)]
  · apply (le_div_iff₀ Spos).mpr
    refine le_trans ?_ ((le_max_left ..).trans (le_max_right ..))
    rw [add_mul,mul_assoc (4:ℝ),add_mul,div_mul_cancel₀ _ Spos.ne',
      mul_assoc (2:ℝ),div_mul_cancel₀ _ Spos.ne']
    have h:=mul_le_mul (pow_le_pow_left₀ dn du 3)
      (show S/√n≤uniformOrderConstant from us) (by positivity) (by positivity)
    rw [show d^3/√n*S=d^3*(S/√n) by ring]
    linarith only [h]
  · rw [mul_div_assoc,mul_div_assoc]
    change Q*q+R*q ≤ movedConstant R Q*q
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) qn₀

theorem move_mean [NeZero n] (x y:Vec n) {d:ℝ} (move:∀i,|y i-x i|≤d):
    |(∑i,y i)/(n:ℝ)| ≤ |(∑i,x i)/(n:ℝ)|+d := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  rw [add_comm]
  apply sub_le_iff_le_add.mp
  refine (abs_sub_abs_le_abs_sub ..).trans ?_
  rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos np,div_le_iff₀ np]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _=>move i).trans_eq
    (by simp [mul_comm]))

end OrdinaryWildThreeHalves.EvenFit.One
end
