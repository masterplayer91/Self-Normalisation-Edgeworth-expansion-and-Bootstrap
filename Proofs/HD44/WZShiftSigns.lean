import HD44.WZShiftDef
import HD44.WZChart
import HD44.WBaseSumSigns
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p] {Y : Rows n p}
variable {D : Rows m p} {I : Finset (Fin p)} {x : Arr p}
open Uniform.Cubic (selectSigns extendI)
open Winner (freq)
variable {P : RowLaw p} {M κ K b ρ q η T t h k : ℝ}

open Osc.Cubic.Observed (piece blockEvent)

theorem probe_cut_nn (qn : 0 ≤ q) (n : ℕ) (D : Rows m p) (t : ℝ) : 0 ≤ cut n D q t := by
  by_cases ex : (crosses n D q t).Nonempty
  · exact qn.trans (le_csInf ex (fun _ h => crosses_lower _ _ _ _ h))
  · rw [cut,Set.not_nonempty_iff_eq_empty.mp ex,Real.sInf_empty]

/-- The signed partition also covers a zero cutoff, by placing the
nonnegative thresholds inside the square roots. -/
theorem probe_partition (Y : Rows n p) (qn : 0 ≤ q) (t : ℝ) (I : Finset (Fin p))
    (i l : Fin n) (h k : ℝ) :
    let L := extendRows (trim Y) (trim Y i) (trim Y l) h k
    probe n q t (trim Y) (trim Y i) (trim Y l) h k I =
      ∑ u : I → Bool,(freq n).real (piece (trim Y)
        (fun j => cut n L q t * columnNorm L j) (h • trim Y i) (k • trim Y l) u) := by
  intro L
  let Q := fun j r => (cut n L q t)^2 * gram L j r
  have eq (j : Fin p) : 1 * √(Q j j) = cut n L q t * columnNorm L j := by
    dsimp only [Q]
    rw [one_mul,sqrt_mul (sq_nonneg _),sqrt_sq (probe_cut_nn qn n L t),norm_gram]
  have part := Osc.Cubic.Observed.signed_sum (trim Y) I Q (h • trim Y i) (k • trim Y l) zero_lt_one
  unfold blockEvent at part
  simp_rw [eq] at part
  exact part

private theorem shifted_iff (ε : Bool) (a b x y d : ℝ) (dp : 0 < d) :
    (if ε then b - y else b + y) < (if ε then x else -x) ↔
    a < Uniform.Cubic.signB ε * x / d + (Uniform.Cubic.signB ε * y / d - (b / d - a)) := by
  have id (r s : ℝ) : r / d + (s / d - (b / d - a)) = (r+s-b)/d + a := by ring
  rw [id]
  cases ε <;> simp only [Uniform.Cubic.signB,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
  all_goals
    rw [show ∀ w : ℝ, a < w / d + a ↔ 0 < w by
      intro w
      rw [lt_add_iff_pos_left,div_pos_iff_of_pos_right dp]]
    constructor <;> intro z <;> linarith

theorem probe_piece (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p))
    (i l : Fin n) (h k : ℝ) (u : I → Bool) :
    let L := extendRows (trim Y) (trim Y i) (trim Y l) h k
    piece (trim Y) (fun j => cut n L q t * columnNorm L j)
      (h • trim Y i) (k • trim Y l) u =
    {z : Vec n | ∀ j : I, boundAt (trim Y) q t j <
      selectSigns I u j * (∑ a,z a*trim Y a j)/√(n:ℝ) + probeShift Y q t I i l h k u j} := by
  intro L
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  ext z
  simp only [piece,Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  simp only [probeShift,chart_shift_exact,Osc.Cubic.Observed.threshold,selectSigns,
    dif_pos j.property,Pi.smul_apply,smul_eq_mul]
  exact shifted_iff (u j) _ _ _ _ _ (sqrt_pos.mpr np)

end HD44.Six.Counts.SparseRank.Tiles
