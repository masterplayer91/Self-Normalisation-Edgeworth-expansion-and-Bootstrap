import HD44.PopProbeTests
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

set_option linter.unusedSectionVars false

variable {S : ℝ}

/-- The population comparison can have larger constants than the fitted
comparison, even after the quantile trial width has been fixed. -/
theorem coverage_two_bases (cst : Constants η J Z L δ) (pr : Prices η M J T Z δ)
    (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (gauss : p * gaussTail q ≤ T)
    (small : goalRate n p < window η M K T κ) (sm : M * goalRate n p ≤ 1)
    (eu : η < 1/2) (price : 2 * millsPrice (wc M T 4) T ≤ A) (tiny : B*goalRate n p ≤ 1)
    (big : exp 4 ≤ A) (large : exp 4 ≤ B) (ha : η ≤ a)
    (room : HD44.Six.scale J Z + 4 + (combined A K T + S) < L)
    (r : RunData P n F q η a M κ K T C A J Z L δ S)
    (obs : ∀ sign ∈ ({-1,1} : Set ℝ),
      Nonempty (BlockTest (sample P n) (r.obs sign) n F q B T κ (goalRate n p)
        (fun _ => 0) a 0)) :
    |coverage P (method (n:=n)) a - a| ≤ allowance C J Z M δ B K T 0 * goalRate n p := by
  obtain ⟨rs,muSmall,lg⟩ := smallness mn (lt_min_iff.mp (lt_min_iff.mp small).1).1
  have t := observed_tails pr law.mom law.std mn cst.eta rs muSmall gauss loc lo
  let bad := excluded P n M Z δ q (η/4) r.ω
  have cost := exceptional mn cst.kn cst.jp cst.dp law.mom sm rs r.ω t
  have dec (x) (ok : x ∉ bad) := r.decision mn kp ku law fac loc lo small eu price big ha cst room
    (show good P M Z δ r.ω x from of_not_not fun ng => ok (Or.inl ng))
    (compare_good pr law.std mn cst.eta rs muSmall lg gauss loc lo r.dom ok)
  have qbound (s : ℝ) (hs : s ∈ ({-1,1} : Set ℝ)) :
      |(sample P n).real {x | r.obs s x = ∅} - a| ≤ (combined B K T + 0) * goalRate n p := by
    obtain ⟨d⟩ := obs s hs
    rw [add_mul,zero_mul]
    exact d.bound kp ku law fac loc large le_rfl (fun _ => le_rfl)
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


def invoice (F : Mat p) (q A : ℝ) (j : Fin p) :=
  (uniformWeights p).w j + expenses F q A j + (uniformWeights p).w j

theorem invoice_exists (ku : 0 < K) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ap : 2 ≤ A) :
    ∃ ω : Weights p (reserveMass A K T), ω.w = invoice F q A ∧
      dominates ω ∧ ∀ j, expenses F q A j ≤ ω.w j := by
  have up : ∑ j, expenses F q A j ≤ incidencePrice A K T :=
    total_expenses ku law fac loc (by linarith)
  have u := reserve (uniformWeights p) ap up
  exact ⟨augment (uniformWeights p) ap up,rfl,u.1,u.2.2⟩

/-- The remaining uniform estimates involve specified Gaussian probes and
individual intersection probabilities only. -/
def ProbeEstimates (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∃ᶠ A in atTop, ∃ᶠ J in atTop, ∃ᶠ L in atTop, ∃ᶠ δ in 𝓝[>] (0:ℝ),
    ∃ᶠ B in atTop, ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
          (∀ Y : Rows n p, good P M 1 δ ω Y →
            FittedLocal Y F q a A T κ M K (budget n 0 ω Y) J 1 L) ∧
          PopulationLocal P n F ω q a B T κ M K J 1 L

end SparseRank
end Counts
end HD44.Six
