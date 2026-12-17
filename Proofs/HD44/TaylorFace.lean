import HD44.Majorant
import Mathlib.Analysis.Calculus.Taylor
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
variable {ω : Weights p C} {j : Fin p} {q : ℝ}

def unitSeg := Set.Icc (0:ℝ) 1
def cubic (f : ℝ → ℝ) := taylorWithinEval f 3 unitSeg 0 1

/-- A scalar restriction of a smooth face to the line from its center to
the empirical slots. The last field uses derivative bounds along the segment. -/
structure PathData (P : RowLaw p) (x : Rows n p) (q a face : ℝ)
    (U : Majorant ω j H) where
  f : ℝ → ℝ
  endpoint : q * |cutoff x j a - f 1| ≤ H*goalRate n p
  jet : cubic f = face
  cd : ContDiffOn ℝ 4 f unitSeg
  fourth : ∀ t ∈ unitSeg,
    q * |iteratedDerivWithin 4 f unitSeg t| ≤ bound4 P x U

theorem cubic_error (qp : 0 < q) {U : Majorant ω j H}
    (d : PathData P x q a b U) :
    q * |cutoff x j a - b| ≤ H*goalRate n p + bound4 P x U := by
  have c : ∀ t ∈ unitSeg, ‖iteratedDerivWithin (3+1) d.f unitSeg t‖ ≤
      bound4 P x U / q := by
    intro t ht
    rw [Real.norm_eq_abs,le_div_iff₀ qp,mul_comm]
    exact d.fourth t ht
  have v := taylor_mean_remainder_bound (f:=d.f) (n:=3)
    (show (0:ℝ) ≤ 1 by norm_num) d.cd (show (1:ℝ) ∈ unitSeg from ⟨zero_le_one,le_rfl⟩) c
  have u : q * |d.f 1 - b| ≤ bound4 P x U := by
    refine le_of_eq_of_le (congrArg (fun z => q * |d.f 1 - z|) d.jet.symm) ?_
    dsimp only
    rw [mul_comm,←le_div_iff₀ qp]
    have r := div_nonneg (nn_bound P U x) qp.le
    change ‖d.f 1 - cubic d.f‖ ≤ _ at v
    norm_num [Real.norm_eq_abs,Nat.factorial] at v
    linarith only [v,r]
  have z := mul_le_mul_of_nonneg_left (abs_sub_le (cutoff x j a) (d.f 1) b) qp.le
  rw [mul_add] at z
  exact z.trans (add_le_add d.endpoint u)

theorem center_of_paths (qp : 0 < q) (reg : Regular P M x)
    (E : Envelope p B) (F : Faces n p)
    {cap : ℝ} (small : H*δ + 1024*H*widthGram n p M 4 ^2 ≤ cap/2)
    (large : H+4*H*slotC M ≤ L^2/2)
    (ds : budget n 0 (E.weights ω) x < δ)
    (U : ∀ j,Majorant ω j H)
    (paths : ∀ j,Nonempty (PathData P x q a (F j x) (U j))) :
    AtCenter q cap L a F x (budget n 0 (E.weights ω) x) := by
  intro j
  obtain ⟨d⟩ := paths j
  have v := (U j).pos
  have r := rate_le x (E.weights ω)
  apply (cubic_error qp d).trans
  refine le_min ((add_le_add (mul_le_mul_of_nonneg_left (r.trans ds.le) v)
    (bound_small reg (U j))).trans small) ?_
  have sc : 0 ≤ slotC M := by unfold slotC;positivity
  have a₁ := mul_le_mul_of_nonneg_left (r.trans (le_add_of_nonneg_right (cc_nn x j))) v
  have a₂ := (bound_charge reg (U j)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (envelope_mono E ω x) (le_refl (columnCost x j)))
      (show 0 ≤ 4*H*slotC M by positivity))
  have a₃ := add_le_add a₁ a₂
  rw [←add_mul] at a₃
  exact a₃.trans (mul_le_mul_of_nonneg_right large
    (add_nonneg (goal_pos.le.trans r) (cc_nn x j)))

end Correction
end HD44.Six
