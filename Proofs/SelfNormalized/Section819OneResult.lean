import SelfNormalized.Section819OneSixth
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

/-- Uniform strict-CDF expansion including the discarded columns.
For every sample size and ambient dimension one exceptional set has
probability at most K D³/n. A common nonnegative remainder has expectation
at most K D³/n. The assertion applies simultaneously to arbitrary
sample-dependent cutoffs in the window. -/
theorem fitted_law {η b L M₆:ℝ}
    (wgt : weightClass ν B) (match3:Matches ν) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (ep:0<η) (eu:η<1/2) (mn:0≤M) (an:0≤M₆) (bp:0<b) (bu:b≤1/2) (ln:0≤L):
    ∃ K:ℝ, 0<K ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Section811.dataClass6 P M κ U M₆ →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃ (E:Set (Rows n p)) (W:Rows n p→ℝ),
    (sample P n).real E ≤ K*(logSize n p^3/n) ∧
    Charge (sample P n) W (K*(logSize n p^3/n)) ∧
    ∀x∉E,∀t:ℝ,0<t → s≤t → 1≤L*√(logSize n p) → |t|≤L*√(logSize n p) →
      2*(((1/κ)/κ)*t^2+1) ≤ (L*√(logSize n p))^2 →
      |leftFit ν x t-affineCDF P A b x t| ≤ W x :=by
  obtain ⟨K,H,step⟩:=uniform_one_sided wgt match3 kp up cp gap ep eu mn bp (by linarith) ln
  let C:=omittedConstant M U B η M₆ b
  have pos:0<C:=omittedConstant_pos an bp _ _ _ _
  refine ⟨K+C+1,by positivity,?_⟩
  intro n p _ _ P A data fac s sn central
  obtain ⟨E,W,err,ch,h⟩:=step n p P A data.1 fac s sn central
  have q:=missed_charge_sixth (n:=n) data wgt A fac mn up ep an bp bu central
  let r:=rate n p
  have rp:0<r:=by
    have en:=zero_lt_one.trans_le (logSize_ge_one n p)
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    unfold r;rw [rate_sqrt_form];positivity
  let F:={x:Rows n p|r^2≤missed ν b s x}
  have z:(sample P n).real F ≤ C*r^2:=by
    refine (q.large (sq_pos_of_pos rp)).trans_eq ?_
    change C*(r^2)^2/r^2=C*r^2
    field_simp;ring
  rw [←rate_squared] at err ch ⊢
  refine ⟨E∪F,(fun x=>W x+r^2),?_,?_,?_⟩
  · refine (measureReal_union_le ..).trans ((add_le_add err z).trans ?_)
    rw [←add_mul];exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
  · have charge:=ch.shift (sq_nonneg r)
    exact ⟨charge.meas,charge.nn,charge.int,charge.est.trans
      (by unfold r;linarith only [mul_nonneg pos.le (sq_nonneg (rate n p))])⟩
  · intro x hx t tp st hH sh eH
    have mm:missed ν b s x≤r^2:=(not_le.mp (fun e=>hx (Or.inr e))).le
    change _≤W x+r^2;rw [add_comm (W x)]
    exact (h x (fun e=>hx (Or.inl e)) t tp st hH sh eH).2.trans (add_le_add mm le_rfl)


end OrdinaryWildThreeHalves.EvenFit.One
