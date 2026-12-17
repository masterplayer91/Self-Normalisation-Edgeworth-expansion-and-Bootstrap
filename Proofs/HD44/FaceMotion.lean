import HD44.RankChart
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}
open Winner GaussianPair
variable {q : ℝ}

abbrev Faces (n p : ℕ) := Fin p → Rows n p → ℝ
def region (F : Faces n p) := {x | ∀ j, score x j ≤ F j x}
def gap (q : ℝ) (F : Faces n p) (j : Fin p) (x : Rows n p) :=
  q * |score x j - F j x|

theorem gap_meas {F : Faces n p} (mf : ∀ j, Measurable (F j)) (j : Fin p) :
    Measurable (gap q F j) := by
  have tr := trim_meas (n:=n) (p:=p)
  have m := mf j
  unfold gap score
  fun_prop

def motion (η T J A L : ℝ) := 2*inverseCost η T*(9*L+scale J A)

/-- One face approximation at the central level is enough for the whole
interval of shifted levels. The cap permits a fixed tube in the tail. -/
def AtCenter (q cap L a : ℝ) (F : Faces n p) (x : Rows n p) (d : ℝ) :=
  ∀ j, q * |cutoff x j a - F j x| ≤ min (cap/2) (L^2/2*(d+columnCost x j))

theorem no_change (qp : 0 < q) (far : b < q*|s-v|) (move : q*|t-v| ≤ b) :
    s ≤ t ↔ s ≤ v := by
  have sep := lt_of_mul_lt_mul_left (move.trans_lt far) qp.le
  constructor
  · intro h
    by_contra! z
    exact (not_le.mpr sep) (by rw [abs_of_pos (sub_pos.mpr z)]; exact (sub_le_sub_right h _).trans (le_abs_self _))
  · intro h
    by_contra! z
    exact (not_le.mpr sep) (by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith [neg_le_abs (t-v)])

theorem levels (cst : Constants η J A L δ) (ha : a ∈ Set.Icc η (1-η))
    (dp : 0 < d) (ds : d < δ) (bd : |v| ≤ J * √d)
    (near : |t-(a-v)| ≤ (9*L+scale J A)*d) :
    central η (a-v) ∧ central η t := by
  have w := (width cst dp ds bd).1
  have u : |v| + |t-(a-v)| ≤ η/2 := by linarith only [w,near]
  have va := (abs_le.mp (show |v| ≤ η/2 from by linarith [abs_nonneg (t-(a-v))]))
  have ta : |t-a| ≤ η/2 := by
    rw [abs_le]; constructor <;>
      linarith only [u, (abs_le.mp near).1, le_abs_self (t-(a-v)),
        neg_le_abs (t-(a-v)),le_abs_self v,neg_le_abs v]
  unfold central
  constructor <;> constructor <;>
    linarith only [va.1,va.2,(abs_le.mp ta).1,(abs_le.mp ta).2,ha.1,ha.2,cst.eta]

theorem bracket (cst : Constants η J A L δ) (ha : a ∈ Set.Icc η (1-η))
    (ch : Chart x q η T) (dp : 0 < d) (ds : d < δ) (bd : |v| ≤ J*√d)
    {cap : ℝ} {F : Faces n p}
    (m : motion η T J A L ≤ L^2/2) (mc : L^2/2*δ ≤ cap/2)
    (app : AtCenter q cap L (a-v) F x d)
    (far : ∀ j, min cap (L^2*(d+columnCost x j)) < gap q F j x)
    (near : |t-(a-v)| ≤ (9*L+scale J A)*d) :
    rawRank (trim x) ≤ t ↔ x ∈ region F := by
  obtain ⟨ca,ct⟩ := levels cst ha dp ds bd near
  rw [decision ch.gate ct]
  apply forall_congr'
  intro j
  apply no_change ch.gate.qp (far j)
  have v₁ : q * |cutoff x j t - cutoff x j (a-v)| ≤ L^2/2*d := by
    apply (ch.change j ca ct).trans
    have ip := Winner.inv_pos ch.gate.ep ch.gate.tp
    have g := mul_le_mul_of_nonneg_left near
      (show 0 ≤ 2*inverseCost η T from by positivity)
    rw [←mul_assoc] at g
    exact g.trans (mul_le_mul_of_nonneg_right m dp.le)
  have v₂ := app j
  have v₃ := mul_le_mul_of_nonneg_left
    (abs_sub_le (cutoff x j t) (cutoff x j (a-v)) (F j x)) ch.gate.qp.le
  rw [mul_add] at v₃
  apply v₃.trans
  have lm : 0 ≤ L^2/2 := by positivity
  apply le_min
  · linarith only [v₁.trans ((mul_le_mul_of_nonneg_left ds.le lm).trans mc),
      v₂.trans (min_le_left _ _)]
  · linarith only [v₁, mul_nonneg lm (cc_nn x j), v₂.trans (min_le_right _ _)]

end Correction
end HD44.Six
