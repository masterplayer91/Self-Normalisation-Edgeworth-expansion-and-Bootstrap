import HD44.JointTails
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

/-- The remaining smooth approximation on the trimmed experiment. -/
def expansion (ν : ProbabilityMeasure ℝ) (x : Rows n p) (ω : Weights p C)
    (η a J K : ℝ) (f : ℝ → ℝ) :=
  let d := budget n 0 ω x
  trimmedFit ν x a (η/2) (scale J K*d) f ∧
  |f a| ≤ J * √d ∧
  ∀ z, |z-a| ≤ η/2 → |f z-f a| ≤ J * √d * |z-a|

structure LocalData (P : RowLaw p) (n : ℕ) (η a M C J T A L δ : ℝ) where
  s : ℝ
  gauss : p*gaussTail s ≤ T
  loc : Location n p s T
  chart : lowerChart P n M 4 s η
  ω : Weights p C
  dom : dominates ω
  h : Rows n p → ℝ → ℝ
  g : Rows n p → ℝ → ℝ
  size : ∀ x, good P M A δ ω x → |h x a| ≤ J * √(budget n 0 ω x)
  first : ∀ x, good P M A δ ω x → expansion Wild45.W₁ x ω η a J A
    (corrected Wild45.W₁ (h x) (g x))
  second : ∀ x, good P M A δ ω x → expansion Wild45.W₂ x ω η a J A
    (corrected Wild45.W₂ (h x) (g x))
  ref : Set (Rows n p)
  population : Sandwich (sample P n) p ref a (L*goalRate n p)
  cap : ℝ
  cap_le : cap ≤ 1
  face : Fin p → Rows n p → ℝ
  thin : ∀ j, Thin P (face j) cap L
  prices : Fin p → Weights p C
  brackets : ∀ x, good P M A δ ω x →
    (∀ j, min cap (L^2*budget n 0 (prices j) x) < face j x) →
    ∀ t, |t-(a-h x a)| ≤ (9*L+scale J A)*budget n 0 ω x →
      (rawRank (trim x) ≤ t ↔ x ∈ ref)


theorem reduce (price : Prices η M J T A δ)
    (mom : Sixth (P:Measure (Vec p)) M) (std : standardRows P)
    (mn : 0 ≤ M) (en : 0 < η) (rs : goalRate n p < 1)
    (sm : (4+2*M)*mu n p < 1) (l : 1 ≤ logInv n p)
    (d : LocalData P n η a M C J T A L δ) : Nonempty (Remaining P n η a M C J A L δ) := by
  refine ⟨⟨d.s,d.gauss.trans price.wide,
    observed_tails price mom std mn en rs sm d.gauss d.loc d.chart,
    d.ω,d.dom,d.h,d.g,d.size,?_,?_,d.ref,d.population,d.cap,d.cap_le,d.face,d.thin,
    d.prices,d.brackets⟩⟩
  · exact fun x g => ⟨fitted_tails price Wild45.weight1 support1 ac1 std mn en rs sm l
      d.gauss d.loc d.chart d.dom g,d.first x g⟩
  · exact fun x g => ⟨fitted_tails price Wild45.weight2 support2 ac2 std mn en rs sm l
      d.gauss d.loc d.chart d.dom g,d.second x g⟩

theorem smallness (mn : 0 ≤ M)
    (q : goalRate n p < (min (exp (-1)) ((4+2*M)⁻¹))^4) :
    goalRate n p < 1 ∧ (4+2*M)*mu n p < 1 ∧ 1 ≤ logInv n p := by
  have d := eps_pos (n:=n) (p:=p)
  rw [←rate_eq] at q
  have e : eps n p < min (exp (-1)) ((4+2*M)⁻¹) := by
    by_contra! b
    exact (not_le.mpr q) (pow_le_pow_left₀ (by positivity) b 4)
  obtain ⟨e,h⟩ := lt_min_iff.mp e
  have u := e.trans (exp_lt_one_iff.mpr (by norm_num))
  have m : mu n p ≤ eps n p := by
    have g := le_mul_of_one_le_left (mu_pos (n:=n) (p:=p)).le (size_lb (n:=n) (p:=p))
    rw [←mu_sq] at g
    unfold eps;linarith only [g]
  refine ⟨?_,?_,?_⟩
  · rw [←rate_eq];exact pow_lt_one₀ d.le u (by decide)
  · rw [mul_comm];rw [← one_div] at h;exact (lt_div_iff₀ (by positivity)).mp (m.trans_lt h)
  · have t := Real.log_lt_log d e
    rw [Real.log_exp] at t
    unfold logInv;linarith

def AnalyticCore (η M κ K b ρ C J T A L δ τ : ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), Nonempty (LocalData P n η a M C J T A L δ)

theorem theorem44_of_local {τ : ℝ} (q : Constants η J A L δ)
    (price : Prices η M J T A δ) (l : 1 ≤ L)
    (eu : η < 1/2) (mn : 0 ≤ M) (cn : 0 ≤ C) (tp : 0 < τ)
    (localData : AnalyticCore η M κ K b ρ C J T A L δ τ) : Target η M κ K b ρ := by
  let r := min τ ((min (exp (-1)) ((4+2*M)⁻¹))^4)
  refine theorem44_of_trimmed q l eu mn cn (τ:=r) (by unfold r;positivity) ?_
  intro n p nz pz rs P law a ha
  obtain ⟨rt,rz⟩ := lt_min_iff.mp rs
  obtain ⟨d⟩ := localData n p rt P law a ha
  obtain ⟨r1,sm,li⟩ := smallness mn rz
  exact reduce price law.mom law.std mn q.eta r1 sm li d

end Mill
end HD44.Six
