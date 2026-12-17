import HD44.TwoRunDecision
import HD44.StatisticalCore
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}
open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S U : ℝ}
variable {h g : Rows n p → ℝ}

/-- Two population tests, plus two tests for each of the two multiplier
laws in RunData. U may depend on the numerical trial widths. -/
def SixTests (P : RowLaw p) (n : ℕ) (F : Mat p)
    (q η a M κ K T C A J Z L δ S U : ℝ) : Prop :=
  ∃ r : RunData P n F q η a M κ K T C A J Z L δ S,
    ∀ sign ∈ ({-1,1} : Set ℝ),
      Nonempty (BlockTest (sample P n) (r.obs sign) n F q A T κ (goalRate n p)
        (fun _ => 0) a (U * goalRate n p))

def allowance (C J Z M δ A K T U : ℝ) := excConst C J Z M δ + (combined A K T + U)

theorem coverage_of_tests (cst : Constants η J Z L δ) (pr : Prices η M J T Z δ)
    (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (gauss : p * gaussTail q ≤ T)
    (small : goalRate n p < window η M K T κ) (sm : M * goalRate n p ≤ 1)
    (eu : η < 1/2) (price : 2 * millsPrice (wc M T 4) T ≤ A) (tiny : A*goalRate n p ≤ 1)
    (big : exp 4 ≤ A) (ha : η ≤ a)
    (room : HD44.Six.scale J Z + 4 + (combined A K T + S) < L)
    (tests : SixTests P n F q η a M κ K T C A J Z L δ S U) :
    |coverage P (method (n:=n)) a - a| ≤ allowance C J Z M δ A K T U * goalRate n p := by
  obtain ⟨r,obs⟩ := tests
  obtain ⟨rs,muSmall,lg⟩ := smallness mn (lt_min_iff.mp (lt_min_iff.mp small).1).1
  have t := observed_tails pr law.mom law.std mn cst.eta rs muSmall gauss loc lo
  let bad := excluded P n M Z δ q (η/4) r.ω
  have cost := exceptional mn cst.kn cst.jp cst.dp law.mom sm rs r.ω t
  have dec (x) (ok : x ∉ bad) := r.decision mn kp ku law fac loc lo small eu price big ha cst room
    (show good P M Z δ r.ω x from of_not_not fun ng => ok (Or.inl ng))
    (compare_good pr law.std mn cst.eta rs muSmall lg gauss loc lo r.dom ok)
  have qbound (s : ℝ) (hs : s ∈ ({-1,1} : Set ℝ)) :
      |(sample P n).real {x | r.obs s x = ∅} - a| ≤ (combined A K T + U) * goalRate n p := by
    obtain ⟨d⟩ := obs s hs
    rw [add_mul]
    exact d.bound kp ku law fac loc big le_rfl (fun _ => le_rfl)
      (by simpa using (goal_pos (n:=n) (p:=p)).le)
      (fun j h => False.elim (not_lt.mpr tiny (by simpa only [losses,add_zero] using h))) (r.meas_obs s)
  have l : (sample P n).real {x | r.obs (-1) x = ∅} ≤
      (sample P n).real bad + coverage P (method (n:=n)) a := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le bad {x | method x a})
    intro x hx
    exact or_iff_not_imp_left.mpr fun ok => (dec x ok).1 hx
  have u : coverage P (method (n:=n)) a ≤
      (sample P n).real bad + (sample P n).real {x | r.obs 1 x = ∅} := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le bad _)
    intro x hx
    exact or_iff_not_imp_left.mpr fun ok => (dec x ok).2 hx
  change (sample P n).real bad ≤ _ at cost
  rw [allowance,add_mul]
  exact abs_le.mpr ⟨by linarith only [l,cost,(abs_le.mp (qbound (-1) (by simp))).1],
    by linarith only [u,cost,(abs_le.mp (qbound 1 (by simp))).2]⟩

theorem choose_location (mn : 0 ≤ M) (en : 0 < η) (kn : 0 ≤ κ) (kp : 0 < K)
    (std : standardRows P) (spec : spectralBounds P κ K) (r : goalRate n p < Mill.limit η M K) :
    ∃ s, Location n p s (locationCost η K) ∧ p*gaussTail s ≤ locationCost η K ∧
      lowerChart P n M 4 s η ∧ located p s η (stepSize η) K := by
  unfold limit at r
  obtain ⟨r1,r2⟩ := lt_min_iff.mp r
  have tp := cost_pos en K
  have cp : 0 < tolerance η K := lt_min (by norm_num) (div_pos
    (div_pos (step_pos en) (by norm_num)) tp)
  have z := width_small mn cp r1
  unfold tolerance at z
  obtain ⟨small,size⟩ := le_min_iff.mp z
  obtain ⟨s,loc,t,atS⟩ := scalar_cut en n p (smallness mn r2).1.le K
  refine ⟨s,loc,t,chart spec std kn kp en.le atS loc small ?_,atS⟩
  rw [mul_comm];exact (le_div_iff₀ tp).mp size


/-- The outstanding analytic obligation. Neither coverage nor the
distribution of a bootstrap quantile occurs in this proposition. -/
def SignedComparisons (η M κ K b ρ : ℝ) : Prop :=
  ∃ C A Z S : ℝ, exp 4 ≤ A ∧ 2 * millsPrice (wc M (locationCost η K) 4) (locationCost η K) ≤ A ∧ 1 ≤ Z ∧
    ∃ᶠ J in atTop, ∃ᶠ L in atTop, ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ U τ : ℝ, 0 < τ ∧
      ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K (locationCost η K) κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q (locationCost η K) →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
          SixTests P n F q η a M κ K (locationCost η K) C A J Z L δ S U

/-- Conditional transfer at the original rate, with C chosen before
n, p, the row law and the coverage level. -/
theorem target_of_signed (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (core : SignedComparisons η M κ K b ρ) :
    HD44.Target η M κ K b ρ := by
  obtain ⟨C,A,Z,S,big,cap,zp,all⟩ := core
  let T := locationCost η K
  obtain ⟨J,gj,tj⟩ := (all.and_eventually (Correction.tuning ep zp M K 1 1)).exists
  obtain ⟨L,gl,tl,room⟩ := (gj.and_eventually (tj.and (eventually_gt_atTop
    (HD44.Six.scale J Z + 4 + (combined A K T + S))))).exists
  obtain ⟨δ,⟨U,τ,tp,d⟩,t⟩ := (gl.and_eventually tl).exists
  have ap : 0 < A := lt_of_lt_of_le (exp_pos _) big
  let r := min (min (min τ (1/A)) (1/(1+M))) (min (window η M K T κ) (Mill.limit η M K))
  have rp : 0 < r := lt_min (lt_min (lt_min tp (by positivity)) (by positivity))
    (lt_min (window_pos mn ep kp K T) (limit_pos η M K mn))
  refine ⟨max (allowance C J Z M δ A K T U) r⁻¹,
    (inv_pos.mpr rp).trans_le (le_max_right _ _),?_⟩
  intro n p nn pp P law
  by_cases hz : goalRate n p < r
  · obtain ⟨h1,h2⟩ := lt_min_iff.mp hz
    obtain ⟨h0,hM⟩ := lt_min_iff.mp h1
    obtain ⟨hτ,hA⟩ := lt_min_iff.mp h0
    have tiny : A*goalRate n p ≤ 1 := by rw [mul_comm];exact (le_div_iff₀ ap).mp hA.le
    obtain ⟨hw,hl⟩ := lt_min_iff.mp h2
    have e := (lt_div_iff₀ (by positivity : 0 < 1+M)).mp hM
    have sm : M*goalRate n p ≤ 1 := by nlinarith [goal_pos (n:=n) (p:=p)]
    obtain ⟨q,loc,gauss,lo,pos⟩ := choose_location mn ep kp.le ku law.std law.spec hl
    obtain ⟨F,fac⟩ := factor_exists kp.le law.spec
    apply csSup_le
    · exact ⟨_,η,⟨le_rfl,by linarith⟩,rfl⟩
    rintro _ ⟨a,ha,rfl⟩
    exact (coverage_of_tests t.constants t.price mn kp ku law fac loc lo gauss hw sm eu cap tiny big ha.1 room
      (d n p hτ hw P law a ha q loc lo pos F fac)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) goal_pos.le)
  · refine (small_sample P ep eu).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) goal_pos.le))
    rw [← div_eq_inv_mul]
    exact (one_le_div rp).mpr (le_of_not_gt hz)

end SparseRank
end Counts
end HD44.Six
