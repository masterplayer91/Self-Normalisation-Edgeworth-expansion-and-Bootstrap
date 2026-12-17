import HD44.Rank
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

variable [NeZero n] [NeZero p] {x : Rows n p} {ν : ProbabilityMeasure ℝ}

def stable (S : Finset (Fin p)) (s low : ℝ) (x : Rows n p) :=
  safe x ∧ quiet S s x ∧ cubeRank x s ≤ low

def bothStable (S : Finset (Fin p)) (s low : ℝ) (x y : Rows n p) :=
  stable S s low x ∧ stable S s low y

def danger (x : Rows n p) (s low : ℝ) :=
  {w | ¬bothStable (changed x) s low (weighted x w) (weighted (trim x) w)}

theorem move_both {y z : Rows n p} (eq : sameOutside (changed x) y z)
    (st : bothStable (changed x) s η y z)
    (gauss : p * gaussTail s ≤ K) (kp : 0 ≤ K)
    (del : K * removed x ≤ b) (bn : 0 ≤ b) (h : η ≤ t) (r : rawRank y ≤ t) :
    rawRank z ≤ t+b := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have cost : (changed x).card * gaussTail s ≤ b := by
    have est := mul_le_mul (changed_count x)
      ((le_div_iff₀ pp).mpr ((mul_comm _ _).le.trans gauss))
      (show 0 ≤ gaussTail s from measureReal_nonneg)
      (sum_nonneg (fun _ _ => num_nn _ _))
    refine est.trans (le_trans ?_ del)
    unfold removed colAvg;exact le_of_eq (by ring)
  exact rank_move st.2.1 st.1.1 (fun j hj i => (eq j hj i).symm) st.2.2.1
    (st.2.2.2.trans h) cost bn r

theorem cdf_bracket (gauss : p * gaussTail s ≤ K) (kp : 0 ≤ K)
    (del : K*removed x ≤ b) (bn : 0 ≤ b) (padded : η ≤ t-b)
    (risk : (sample ν n).real (danger x s η) ≤ b) :
    fit ν (trim x) (t-b) ≤ b+fit ν x t ∧ fit ν x t ≤ b+fit ν (trim x) (t+b) := by
  have e (w : Fin n → ℝ) := weighted_same x w
  have z (w) (hw : w ∉ danger x s η) :
      bothStable (changed x) s η (weighted x w) (weighted (trim x) w) := not_not.mp hw
  constructor
  · refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add risk le_rfl))
    intro w h
    apply or_iff_not_imp_left.mpr; intro hw
    have r := move_both (x:=x) (y:=weighted (trim x) w) (z:=weighted x w)
      (fun j hj i => (e w j hj i).symm) ⟨(z w hw).2,(z w hw).1⟩ gauss kp del bn padded h
    rwa [sub_add_cancel] at r
  · refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add risk le_rfl))
    intro w h
    apply or_iff_not_imp_left.mpr;intro hw
    exact move_both (e w) (z w hw) gauss kp del bn (padded.trans (sub_le_self _ bn)) h

/-- A signed correction f estimated at deterministic levels for the
trimmed experiment. No quantiles enter this condition. -/
def trimmedFit (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (a radius b : ℝ) (f : ℝ → ℝ) :=
  ∀ r, |r-a| ≤ radius → Sandwich (sample ν n) p
    {w | rawRank (weighted (trim x) w) ≤ r} (r+f r) b

theorem restore (gauss : p * gaussTail s ≤ K) (kp : 0 ≤ K)
    (del : K*removed x ≤ b) (bn : 0 ≤ b) (padded : η ≤ a-r)
    (risk : (sample ν n).real (danger x s η) ≤ b) {f : ℝ → ℝ}
    (wp : 0 ≤ w) (fitY : trimmedFit ν x a r b f) (lp : 0 ≤ L)
    (smooth : ∀ z, |z-a| ≤ r → |f z-f a| ≤ L* |z-a|)
    (inside : |f a| + 2*w + b ≤ r) (pay : 3*b + L*(|f a| + 2*w + b) ≤ w) :
    LocalFit ν x a (f a) w := by
  intro t ht
  have tt : |t-a| ≤ |f a|+2*w := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with e|e <;> rw [e,abs_le] <;> constructor <;>
      linarith [le_abs_self (f a),neg_le_abs (f a)]
  have zl : |t-b-a| ≤ |f a|+2*w+b := by
    rw [abs_le];constructor <;> linarith [(abs_le.mp tt).1,(abs_le.mp tt).2]
  have zh : |t+b-a| ≤ |f a|+2*w+b := by
    rw [abs_le];constructor <;> linarith [(abs_le.mp tt).1,(abs_le.mp tt).2]
  have l := (fitY (t-b) (zl.trans inside)).bound
  have h := (fitY (t+b) (zh.trans inside)).bound
  change |fit ν (trim x) (t-b) - _| ≤ b at l
  change |fit ν (trim x) (t+b) - _| ≤ b at h
  have sl := (smooth (t-b) (zl.trans inside)).trans (mul_le_mul_of_nonneg_left zl lp)
  have sh := (smooth (t+b) (zh.trans inside)).trans (mul_le_mul_of_nonneg_left zh lp)
  have g := cdf_bracket (t:=t) gauss kp del bn
    (by linarith [(abs_le.mp zl).1]) risk
  exact abs_le.mpr ⟨by linarith only [g.1,(abs_le.mp sl).1,(abs_le.mp l).1,pay],
    by linarith only [g.2,(abs_le.mp sh).2,(abs_le.mp h).2,pay]⟩

end HD44.Six
