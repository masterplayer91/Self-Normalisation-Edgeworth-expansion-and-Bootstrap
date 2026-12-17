import HD44.WZDiagDef
import HD44.WZDiagAugment
import HD44.WZShiftSigns
import HD44.WZChart
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

variable {D g : ℝ} {W : Weights p D} {v : I → ℝ}
variable {P : RowLaw p} {j : ι → Coord p}

open Winner (freq)
open Osc.Cubic.Observed (piece blockEvent piece_meas threshold)
variable {h : ℝ}

theorem diag_chart (Y : Rows n p) (q t : ℝ) (i : Fin n) (hn : 0 ≤ h) (j : Fin p) :
    TrialPoly.chart Y q t j (h • shiftArr Y i) =
      boundAt (perturb (trim Y) i h) q t j := by
  have eq : scatterAt Y (h • shiftArr Y i) = gram (perturb (trim Y) i h) := by
    funext a b
    simp only [scatterAt,shiftArr,perturb_gram _ _ hn,Pi.smul_apply,smul_eq_mul]
    have mp := mu_pos (n:=n) (p:=p)
    field_simp
    ring
  exact chart_rect (order_le_rows n p) eq q t j

theorem diag_partition (D : Rows n p) (sd : safe D) (qn : 0 ≤ q) (t : ℝ)
    (I : Finset (Fin p)) :
    diagonal n D q t I = ∑ u : I → Bool, (freq n).real
      (piece D (fun j => cut n D q t * columnNorm D j) 0 0 u) := by
  let Q := fun j r => (cut n D q t)^2 * gram D j r
  have eq (j : Fin p) : 1 * √(Q j j) = cut n D q t * columnNorm D j := by
    dsimp only [Q]
    rw [one_mul,sqrt_mul (sq_nonneg _),sqrt_sq (probe_cut_nn qn n D t),norm_gram]
  have part := Osc.Cubic.Observed.signed_sum D I Q 0 0 zero_lt_one
  unfold blockEvent at part
  simp_rw [eq] at part
  refine Eq.trans ?_ part
  unfold diagonal hits
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  have cp : 0 < columnNorm D j := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (sd j))
  simp only [linCol,Pi.zero_apply,add_zero,abs_div,abs_of_pos cp,lt_div_iff₀ cp]

theorem diag_safe (Y : Rows n p) (sy : safe Y) (i : Fin n) (hn : 0 ≤ h) :
    safe (perturb Y i h) := by
  intro j
  have cp : 0 < columnNorm Y j := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (sy j))
  apply ne_of_gt
  rw [norm_gram] at cp ⊢
  rw [perturb_gram _ _ hn,mul_assoc,←sq]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mp cp) (by positivity))

theorem diag_scaled_piece (Y : Rows n p) (i : Fin n) (h : ℝ) (a : Vec p)
    (u : I → Bool) :
    {z : Vec n | (fun j => if j=i then √(1+h)*z j else z j) ∈ piece Y a 0 0 u} =
    piece (perturb Y i h) a 0 0 u := by
  have eq (z : Vec n) (j : Fin p) :
      (∑ l, (if l=i then √(1+h)*z l else z l) * Y l j) =
      ∑ l, z l * perturb Y i h l j := by
    apply sum_congr rfl
    intro l _
    unfold perturb
    split <;> ring
  ext z
  simp only [Set.mem_setOf_eq,piece,eq]

end HD44.Six.Counts.SparseRank.Tiles
