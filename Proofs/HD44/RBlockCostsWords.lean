import HD44.RBlockCostsLocal
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)}

open scoped ContDiff
open Steps Tilt.Jet
variable {g : Spec p → ℝ} {z : Spec p}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {a u : ℝ} {r : Fin p} {J : Coord p → ℝ} {nn : ∀ i,0 ≤ J i}

/-- Bounds for every ordered derivative, with covariance directions
stretched by D/q². No exchange of derivative order is needed. -/
def StretchedWords (n : ℕ) [NeZero n] (q : ℝ) (g : Spec p → ℝ) (z : Spec p)
    (k : ℕ) (H : ℝ) :=
  ∀ vs : List (Option (Coord p)), vs.length ≤ k →
    |jet (vs.map (stretched n p q)) g z| ≤ H

theorem StretchedWords.val (h : StretchedWords n q g z k H) : |g z| ≤ H :=
  h [] (Nat.zero_le _)

theorem StretchedWords.edge (h : StretchedWords n q g z (k+1) H)
    (hg : ContDiffAt ℝ ∞ g z) (i : Option (Coord p)) (an : 0 ≤ a) :
    StretchedWords n q (along (a • stretched n p q i) g) z k (a*H) := by
  intro vs hv
  have eq := cons_sum hg (fun _ : Unit => a) (fun _ => stretched n p q i)
    (vs.map (stretched n p q))
  simp only [Fintype.sum_unique] at eq
  rw [←jet,eq,abs_mul,abs_of_nonneg an]
  exact mul_le_mul_of_nonneg_left (h (i::vs) (Nat.succ_le_succ hv)) an

theorem StretchedWords.horiz (h : StretchedWords n q g z (k+1) H)
    (hg : ContDiffAt ℝ ∞ g z) (qp : 0 < q) (i : Coord p) :
    StretchedWords n q (along (basisVec i,(0:ℝ)) g) z k (q^2 / Dsize n p * H) := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have e := h.edge hg (some i) (by positivity : 0 ≤ q^2 / Dsize n p)
  have eq : (q^2 / Dsize n p) • stretched n p q (some i) = (basisVec i,(0:ℝ)) := by
    simp only [stretched,Prod.smul_mk,smul_zero,smul_smul]
    rw [show q^2 / Dsize n p * (Dsize n p / q^2) = 1 by field_simp,one_smul]
  rwa [eq] at e

theorem StretchedWords.vertical (h : StretchedWords n q g z (k+1) H) :
    StretchedWords n q (along ((0:Arr p), q⁻¹) g) z k H := by
  intro vs hv
  exact h (none::vs) (Nat.succ_le_succ hv)

/-- At each stage the only possible nonzero horizontal children are the
ordered pairs belonging to the minor. -/
def branching (T : ℝ) (c : ℕ) := 2 + (c:ℝ)^2*T

theorem branching_lb (tu : 1 ≤ T) (c : ℕ) : 1 ≤ branching T c := by
  have tn := zero_le_one.trans tu
  exact le_add_of_le_of_nonneg (by norm_num) (by positivity)

theorem word_cost_bound (loc : Location n p q T)
    (d : Frame (Option (Coord p)) (Spec p))
    (axis : d.axis = (frame q J nn).axis)
    (hg : ContDiffAt ℝ ∞ g z) (locality : Restricted I g)
    (h : StretchedWords n q g z k H) :
    d.cost z k false g ≤ branching T I.card ^ k * H := by
  induction k generalizing g H with
  | zero => simpa only [pow_zero,one_mul] using h.val
  | succ k ih =>
    have hn := (abs_nonneg _).trans h.val
    have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
    have b := one_le_pow₀ (branching_lb loc.Ap I.card) (n:=k)
    have base := h.val.trans (le_mul_of_one_le_left hn b)
    have v := ih (smooth_along hg _) (locality.along_axis _) h.vertical
    have hs : ∑ i : Coord p,d.cost z k false (along (basisVec i,(0:ℝ)) g) ≤
        (I.card:ℝ)^2 * (branching T I.card ^ k * (T*H)) := by
      refine restricted_sum _ _ ?_ ?_
      · intro i
        have r := ih (smooth_along hg _) (locality.along_axis _) (h.horiz hg loc.sp i)
        exact r.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((div_le_iff₀ dp).mpr loc.up) hn) (zero_le_one.trans b))
      · intro i hi
        rw [locality.vanish i hi,d.zero_cost]
    rw [Frame.cost]
    simp only [Frame.fee,Bool.false_eq_true,↓reduceIte,zero_mul,add_zero,Fintype.sum_option,axis]
    refine (add_le_add base (add_le_add v hs)).trans_eq ?_
    rw [pow_succ]
    unfold branching
    ring

end HD44.Six.Counts.SparseRank.TrialPoly
