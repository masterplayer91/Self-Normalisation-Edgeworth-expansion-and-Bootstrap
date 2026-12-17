import HD44.Sparse
import HD44.Endpoint
import HD44.Row
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 1800000
variable {m n p k l : ℕ} {a b c s t u v x y z D M K L A B C δ η ρ κ : ℝ}

def correl {p} (P : RowLaw p) (i j : Fin p) : ℝ :=
  ∫ x, x i * x j ∂(P : Measure (Vec p))
def standardRows {p} (P : RowLaw p) : Prop :=
  ∀ j, (∫ x, x j ∂(P : Measure (Vec p))) = 0 ∧ correl P j j = 1
def spectralBounds {p} (P : RowLaw p) (κ K : ℝ) : Prop :=
  ∀ z : Vec p, κ * (∑ i, z i ^ 2) ≤ (∑ i, ∑ j, z i * correl P i j * z j) ∧
             (∑ i, ∑ j, z i * correl P i j * z j) ≤ K * (∑ i, z i ^ 2)
def liftIndices (p d : ℕ) : Finset (Fin p → Fin (d+1)) := by
  classical
  exact univ.filter (fun e => 1 ≤ (∑ j, (e j : ℕ)) ∧ (∑ j, (e j : ℕ)) ≤ d)
def liftGap {p} (P : RowLaw p) (d : ℕ) (b ρ : ℝ) : Prop :=
  ∀ t : (Fin p → Fin (d+1)) → ℝ, b^2 ≤ ∑ e ∈ liftIndices p d, (t e)^2 →
  ‖∫ x, Complex.exp (Complex.I * ((∑ e ∈ liftIndices p d, t e *
    (∏ j, (x j)^(e j : ℕ))) : ℝ)) ∂(P : Measure (Vec p))‖ ≤ ρ
structure Laws (P : RowLaw p) (M κ K b ρ : ℝ) : Prop where
  std : standardRows P
  mom : Sixth (P:Measure (Vec p)) M
  spec : spectralBounds P κ K
  gap : liftGap P 4 b ρ

/-- The order of quantifiers forbids dependence of the constant on p and P. -/
def Target (η M κ K b ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], ∀ P : RowLaw p,
    Laws P M κ K b ρ → uniformError P (method (n:=n)) η ≤ C * goalRate n p

variable [NeZero p] {P : RowLaw p}

def testFit (ν : ProbabilityMeasure ℝ) (x : Rows n p) (a h g w : ℝ) : Prop :=
  let H := h+(Wild45.raw ν 4-1)*g
  ∀ t ∈ ({a-H-2*w,a-H+2*w} : Set ℝ),
    Sandwich (sample ν n) p {z | rawRank (weighted x z) ≤ t} (t+H) w

theorem testFit.local_fit {ν : ProbabilityMeasure ℝ} {x : Rows n p} {h g w : ℝ}
    (q : testFit ν x a h g w) : LocalFit ν x a (h+(Wild45.raw ν 4-1)*g) w :=
  fun t ht => (q t ht).bound

theorem event_bound {E F G : Set (Rows n p)}
    (bd : |(sample P n).real F - a| ≤ b)
    (eq : ∀ x, x ∉ G → (x ∈ E ↔ x ∈ F)) :
    |(sample P n).real E - a| ≤ b + (sample P n).real G := by
  have lo : (sample P n).real F ≤ (sample P n).real G + (sample P n).real E :=
    le_trans (measureReal_mono (fun x h => or_iff_not_imp_left.mpr
      (fun u => (eq x u).mpr h) : F ⊆ G ∪ E)) (measureReal_union_le _ _)
  have hi : (sample P n).real E ≤ (sample P n).real G + (sample P n).real F :=
    le_trans (measureReal_mono (fun x h => or_iff_not_imp_left.mpr
      (fun u => (eq x u).mp h) : E ⊆ G ∪ F)) (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp bd).1],by linarith [(abs_le.mp bd).2]⟩

/-- Deterministic uniform price version. No test on the probability of a
crossing involving the fitted quantiles is used. -/
theorem fixed_price (P : RowLaw p) [NeZero n] {h g : Rows n p → ℝ}
    {bad : Set (Rows n p)} {w : ℝ} (wp : 0 < w)
    (left : Sandwich (sample P n) p {x | rawRank x + h x ≤ a-9*w} (a-9*w) w)
    (right : Sandwich (sample P n) p {x | rawRank x + h x ≤ a+9*w} (a+9*w) w)
    (small : (sample P n).real bad ≤ w)
    (both : ∀ x, x ∉ bad → testFit Wild45.W₁ x a (h x) (g x) w ∧
        testFit Wild45.W₂ x a (h x) (g x) w) :
    |coverage P (method (n:=n)) a - a| ≤ 11*w := by
  have low : (sample P n).real {x | rawRank x + h x ≤ a-9*w}
      ≤ (sample P n).real bad + coverage P (method (n:=n)) a := by
    refine le_trans ?_ (measureReal_union_le bad {x|method x a})
    refine measureReal_mono ?_
    intro x hx
    refine or_iff_not_imp_left.mpr fun ok => ?_
    obtain ⟨r,s⟩ := both x ok
    change rawRank x ≤ calibrated x a
    change rawRank x + h x ≤ a-9*w at hx
    linarith [(abs_le.mp (cancel x wp ⟨r.local_fit,s.local_fit⟩)).1]
  have high : coverage P (method (n:=n)) a ≤ (sample P n).real bad +
      (sample P n).real {x | rawRank x + h x ≤ a+9*w} := by
    refine le_trans ?_ (measureReal_union_le bad _)
    refine measureReal_mono ?_
    intro x hx
    refine or_iff_not_imp_left.mpr fun ok => ?_
    obtain ⟨r,s⟩ := both x ok
    change rawRank x ≤ calibrated x a at hx
    change rawRank x + h x ≤ a+9*w
    linarith [(abs_le.mp (cancel x wp ⟨r.local_fit,s.local_fit⟩)).2]
  exact abs_le.mpr ⟨by linarith only [small,low,(abs_le.mp left.bound).1],
    by linarith only [small,high,(abs_le.mp right.bound).2]⟩

end HD44
