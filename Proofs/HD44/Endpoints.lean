import HD44.Regular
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
    {ω : Weights p C} {J A B : ℝ}

structure Constants (η J K L δ : ℝ) : Prop where
  eta : 0 < η
  jp : 0 ≤ J
  kn : 0 ≤ K
  lp : 0 < L
  dp : 0 < δ
  mild : J*√δ ≤ 1/8
  room : J*√δ + (9*L+scale J K)*δ ≤ η/2
  large : 8*scale J K + 2*J^2 ≤ L

theorem width {d : ℝ} (q : Constants η J K L δ) (dp : 0 < d) (ds : d < δ)
    {v : ℝ} (bd : |v| ≤ J*√d) :
    |v| + 9*(L*d) + scale J K*d ≤ η/2 ∧
    3*(scale J K*d) + (J*√d)*(|v| + 2*(L*d) + scale J K*d) ≤ L*d := by
  have jp := q.jp
  have lp := q.lp
  have sn : 0 ≤ scale J K := by unfold scale;positivity
  have mono := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ds.le) jp
  constructor
  · linarith only [q.room,bd,mono,mul_le_mul_of_nonneg_left ds.le
      (by positivity : 0 ≤ 9*L+scale J K)]
  have a := mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ J * √d)
  rw [←sq,mul_pow,Real.sq_sqrt dp.le] at a
  have e := mul_le_mul_of_nonneg_right (mono.trans q.mild)
    (by positivity : 0 ≤ 2*(L*d)+scale J K*d)
  linarith only [a,e,mul_le_mul_of_nonneg_right q.large dp.le, mul_nonneg sn dp.le,
    mul_pos lp dp]

def corrected (ν : ProbabilityMeasure ℝ) (h g : ℝ → ℝ) (u : ℝ) :=
  h u + (Wild45.raw ν 4 - 1)*g u

def fittedTests (ν : ProbabilityMeasure ℝ) (x : Rows n p) (ω : Weights p C)
    (s η a J K : ℝ) (f : ℝ → ℝ) :=
  let d := budget n 0 ω x
  fitTails ν x K J s (η/4) ∧
  trimmedFit ν x a (η/2) (scale J K*d) f ∧
  |f a| ≤ J * √d ∧
  ∀ z, |z-a| ≤ η/2 → |f z-f a| ≤ J * √d * |z-a|

theorem from_trimmed (q : Constants η J K L δ)
    (lo : η ≤ a) (gauss : p*gaussTail s ≤ J) (dom : dominates ω)
    (ok : good P M K δ ω x) {f : ℝ → ℝ}
    (tests : fittedTests ν x ω s η a J K f) :
    LocalFit ν x a (f a) (L*budget n 0 ω x) := by
  obtain ⟨risk,law,bd,lip⟩ := tests
  have dp := budget_pos (n:=n) (K:=0) le_rfl ω x
  have c := width q dp ok.2.2 bd
  have m := mul_pos q.lp dp
  exact restore gauss q.jp (shift_enough q.jp dom x K) (shift_positive q.jp ω x K)
    (by linarith [q.eta]) (risk_le q.jp dom ok risk) m.le law
    (mul_nonneg q.jp (sqrt_nonneg _)) lip (by linarith [c.1]) c.2

theorem calibrated_bound (q : Constants η J K L δ)
    (lo : η ≤ a) (gauss : p*gaussTail s ≤ J) (dom : dominates ω)
    (ok : good P M K δ ω x) {h g : ℝ → ℝ}
    (t₁ : fittedTests Wild45.W₁ x ω s η a J K (corrected Wild45.W₁ h g))
    (t₂ : fittedTests Wild45.W₂ x ω s η a J K (corrected Wild45.W₂ h g)) :
    |calibrated x a - (a-h a)| ≤ 9*(L*budget n 0 ω x) :=
  cancel x (g:=g a) (mul_pos q.lp (budget_pos le_rfl ω x))
    ⟨from_trimmed q lo gauss dom ok t₁,from_trimmed q lo gauss dom ok t₂⟩

theorem central_event (q : Constants η J K L δ)
    (lo : η ≤ a) (gauss : p*gaussTail s ≤ J) (dom : dominates ω)
    (ok : good P M K δ ω x) (st : bothStable (changed x) s (η/4) x (trim x))
    {h g : ℝ → ℝ} (hb : |h a| ≤ J * √(budget n 0 ω x))
    (t₁ : fittedTests Wild45.W₁ x ω s η a J K (corrected Wild45.W₁ h g))
    (t₂ : fittedTests Wild45.W₂ x ω s η a J K (corrected Wild45.W₂ h g))
    {E : Prop}
    (cmp : ∀ u : ℝ, |u-(a-h a)| ≤ (9*L+scale J K)*budget n 0 ω x →
      (rawRank (trim x) ≤ u ↔ E)) :
    method x a ↔ E := by
  let d := budget n 0 ω x
  let w := scale J K*d
  let t := calibrated x a
  have b : |t-(a-h a)| ≤ 9*(L*d) := calibrated_bound q lo gauss dom ok t₁ t₂
  have wn : 0 ≤ w := shift_positive q.jp ω x K
  have z : |h a|+9*(L*d)+w ≤ η/2 := (width q (budget_pos le_rfl _ _) ok.2.2 hb).1
  have low : η/4 ≤ t-w := by linarith only [lo,q.eta,(abs_le.mp b).1,z,le_abs_self (h a)]
  have m := observed_move q.jp dom gauss st K low
  have r : (9*L+scale J K)*budget n 0 ω x = 9*(L*d)+w := by unfold w d;ring
  have less := cmp (t-w) (by rw [r,abs_le];constructor <;>
    linarith [(abs_le.mp b).1,(abs_le.mp b).2])
  have more := cmp (t+w) (by rw [r,abs_le];constructor <;>
    linarith [(abs_le.mp b).1,(abs_le.mp b).2])
  exact ⟨fun e => more.mp (m.2 e),fun e => m.1 (less.mpr e)⟩

end HD44.Six
