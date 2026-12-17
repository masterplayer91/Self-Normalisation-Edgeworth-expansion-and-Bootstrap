import HD44.Faces
import HD44.Projection
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

variable [NeZero n] [NeZero p] {J A : ℝ}

/-- Analytic tasks left after the truncation, charge, rank and
deterministic transfer lemmas. No raw rank quantile or full-sample
coverage probability is required as an input. -/
structure Remaining (P : RowLaw p) (n : ℕ) (η a M C J A L δ : ℝ) where
  s : ℝ
  gauss : p*gaussTail s ≤ J
  observed : obsTails P n A J s (η/4)
  ω : Weights p C
  dom : dominates ω
  h : Rows n p → ℝ → ℝ
  g : Rows n p → ℝ → ℝ
  size : ∀ x, good P M A δ ω x → |h x a| ≤ J * √(budget n 0 ω x)
  first : ∀ x, good P M A δ ω x → fittedTests Wild45.W₁ x ω s η a J A
    (corrected Wild45.W₁ (h x) (g x))
  second : ∀ x, good P M A δ ω x → fittedTests Wild45.W₂ x ω s η a J A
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

def coverageConstant (C J A L M δ : ℝ) :=
  L + (excConst C J A M δ + 11*L*faceSize C L M)

theorem coverage_of_trimmed (q : Constants η J A L δ) (l : 1 ≤ L) (lo : η ≤ a)
    (mn : 0 ≤ M) (cn : 0 ≤ C) (mom : Sixth (P:Measure (Vec p)) M)
    (sm : M*goalRate n p ≤ 1) (rs : goalRate n p < 1)
    (d : Remaining P n η a M C J A L δ) :
    |coverage P (method (n:=n)) a - a| ≤
      coverageConstant C J A L M δ * goalRate n p := by
  let B := excluded P n M A δ d.s (η/4) d.ω
  let E := {x | ∃ j, d.face j x ≤ min d.cap (L^2*budget n 0 (d.prices j) x)}
  have bz := exceptional mn q.kn q.jp q.dp mom sm rs d.ω d.observed
  have ez := thin_transfer mom mn cn l d.cap_le d.prices d.face d.thin
  have eq (x) (hx : x ∉ B ∪ E) : method x a ↔ x ∈ d.ref := by
    have goodx : good P M A δ d.ω x := by
      by_contra ne; exact hx (Or.inl (Or.inl ne))
    have st : bothStable (changed x) d.s (η/4) x (trim x) := by
      by_contra ne; exact hx (Or.inl (Or.inr ne))
    have far (j) : min d.cap (L^2*budget n 0 (d.prices j) x) < d.face j x :=
      lt_of_not_ge fun z => hx (Or.inr ⟨j,z⟩)
    exact central_event q lo d.gauss d.dom goodx st (d.size x goodx)
      (d.first x goodx) (d.second x goodx) (d.brackets x goodx far)
  refine (event_bound (E:={x|method x a}) d.population.bound eq).trans ?_
  exact (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add bz ez))).trans_eq
    (by unfold coverageConstant;ring)

/-- This is a named obligation, not an axiom. It is to be derived from Laws. -/
def Needs (η M κ K b ρ C J A L δ τ : ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), Nonempty (Remaining P n η a M C J A L δ)

theorem theorem44_of_trimmed {τ : ℝ} (q : Constants η J A L δ) (l : 1 ≤ L)
    (eu : η < 1/2) (mn : 0 ≤ M) (cn : 0 ≤ C)
    (tp : 0 < τ) (needs : Needs η M κ K b ρ C J A L δ τ) :
    Target η M κ K b ρ := by
  let r := min τ (1/(1+M))
  have rp : 0 < r := by unfold r; positivity
  refine ⟨max (coverageConstant C J A L M δ) r⁻¹,
    (inv_pos.mpr rp).trans_le (le_max_right _ _),?_⟩
  intro m j nz jz Q law
  by_cases hz : goalRate m j < r
  · have hs := lt_min_iff.mp hz
    have e := (lt_div_iff₀ (by positivity : 0 < 1+M)).mp hs.2
    have rs : goalRate m j < 1 := by
      nlinarith [goal_pos (n:=m) (p:=j)]
    have small : M*goalRate m j ≤ 1 := by nlinarith [goal_pos (n:=m) (p:=j)]
    apply csSup_le
    · exact ⟨_,η,⟨le_rfl,by linarith⟩,rfl⟩
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨d⟩ := needs m j hs.1 Q law a ha
    exact (coverage_of_trimmed q l ha.1 mn cn law.mom small rs d).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) goal_pos.le)
  · refine (small_sample Q q.eta eu).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) goal_pos.le))
    rw [← div_eq_inv_mul]
    exact (one_le_div rp).mpr (le_of_not_gt hz)

end HD44.Six
