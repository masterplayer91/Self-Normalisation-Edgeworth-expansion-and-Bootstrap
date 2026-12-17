import HD44.ObsPolyPSD
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}


def normalized (n : ℕ) (D : Rows m p) : Counts.Mat p := fun i j => gram D i j / n

theorem chart (mn : 0 ≤ M) (r : Regime n p M κ) (cl : withinChart P n M (gram D))
    (bound : I.card ≤ order n p) :
    Counts.Chart P (Counts.patch P (normalized n D) I) I (Dsize n p) (Counts.SparseRank.radius M) := by
  have d := zero_le_one.trans (size_lb (n:=n) (p:=p))
  have rn : 0 ≤ Counts.SparseRank.radius M := by unfold Counts.SparseRank.radius Mill.slack; positivity
  constructor
  · ext i j
    have e : normalized n D j i = normalized n D i j := by
      unfold normalized gram; simp only [mul_comm]
    simp only [Matrix.conjTranspose_apply,star_trivial,Counts.patch,e,corr_symm P j i,and_comm (a:=j ∈ I)]
  intro i j
  constructor
  · intro h; simp [Counts.patch,h]
  unfold Counts.patch
  split
  · rw [mul_assoc]
    exact (mul_le_mul (Nat.cast_le.mpr bound) (cl i j) (by positivity) (by positivity)).trans
      (order_width mn r.large)
  · simpa using rn

theorem diag_pos {Q : CovArray p} (std : standardRows P) (r : Regime n p M κ)
    (cl : withinChart P n M Q) (j : Fin p) : 0 < Q j j := by
  have b := ((le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (cl j j)).trans r.cap
  rw [(std j).2,abs_le] at b
  have h : 0 < Q j j / n := by linarith
  simpa using (lt_div_iff₀ (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n)).mp h

theorem safe_of_chart (std : standardRows P) (r : Regime n p M κ)
    (cl : withinChart P n M (gram D)) : safe D := by
  intro j
  rw [norm_gram]
  exact (Real.sqrt_pos.mpr (diag_pos std r cl j)).ne'

theorem regular_of_chart (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : withinChart P n M (gram D)) : Tilt.Regular n D := by
  intro I hi
  rcases I.eq_empty_or_nonempty with h|ne
  · exact ⟨⟨fun _ => 0,rfl,contDiff_const,by simp [h]⟩⟩
  have ch := chart mn r cl hi
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have el := Counts.block_elliptic kp law.spec ch.sym dp ch.near r.patchable ne
  apply minor_lift (d := n) (Counts.full_pd (by linarith : 0 < κ/2) ch.sym el)
  intro i he j hj
  simp [Counts.patch,he,hj,normalized]

theorem line_lift (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (g : Mill.design P M Y) (hv : v ∈ unitSeg) :
    ∃ D : Rows p p,scatter P n (v • centered P Y) = gram D ∧
      safe D ∧ Tilt.Regular n D := by
  obtain ⟨D,h⟩ := line_factor P Y hv
  have a := close_line mn law.mom r.small g hv
  rw [h] at a
  exact ⟨D,h,safe_of_chart law.std r a,regular_of_chart mn kp law r a⟩


end Observed
end Cubic
end Osc
end HD44.Six
