import HD44.XGProbeDef
import HD44.WZShiftSigns
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

open Osc.Cubic.Observed (piece blockEvent)
open Tiles (probe_cut_nn)
theorem probe_partition (n : ℕ) [NeZero n] (F : Mat p) (qn : 0 ≤ q) (t : ℝ) (I : Finset (Fin p))
    (i l : Vec p) (h k : ℝ) :
    let L := extendRows (rowsOf F) i l h k
    probe n q t (rowsOf F) i l h k I =
      ∑ u : I → Bool,(freq p).real (piece (rowsOf F)
        (fun j => cut n L q t * columnNorm L j) (h • i) (k • l) u) := by
  intro L
  let Q := fun j r => (cut n L q t)^2 * gram L j r
  have eq (j : Fin p) : 1 * √(Q j j) = cut n L q t * columnNorm L j := by
    dsimp only [Q]
    rw [one_mul,sqrt_mul (sq_nonneg _),sqrt_sq (probe_cut_nn qn n L t),norm_gram]
  have part := Osc.Cubic.Observed.signed_sum (rowsOf F) I Q (h • i) (k • l) zero_lt_one
  unfold blockEvent at part
  simp_rw [eq] at part
  exact part

theorem probe_piece (n : ℕ) [NeZero n] (F : Mat p) (q t : ℝ) (I : Finset (Fin p))
    (i l : Vec p) (h k : ℝ) (u : I → Bool) :
    let L := extendRows (rowsOf F) i l h k
    piece (rowsOf F) (fun j => cut n L q t * columnNorm L j)
      (h • i) (k • l) u =
    {z : Vec p | ∀ j : I, cut n (rowsOf F) q t <
      selectSigns I u j * (∑ a,z a*rowsOf F a j) + probeShift n F q t I i l h k u j} := by
  intro L
  ext z
  simp only [piece,Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  simp only [probeShift,chart_shift_exact,Osc.Cubic.Observed.threshold,selectSigns,
    dif_pos j.property,Pi.smul_apply,smul_eq_mul]
  cases u j <;> simp [Uniform.Cubic.signB] <;> constructor <;> intro zz <;> linarith


theorem probe_full (n : ℕ) [NeZero n] (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (qn : 0 ≤ q) (i l : Vec p) (h k t : ℝ) :
    probe n q t (rowsOf F) i l h k I =
      Tiles.fullMass I (fun _ => cut n (rowsOf F) q t) (probeWave n P F q t I κ i l h k) := by
  rw [probe_partition n F qn,Tiles.fullMass]
  apply sum_congr rfl
  intro u _
  rw [probe_piece]
  exact (wave_shift_orthant kp law fac u (probeShift n F q t I i l h k u)
    (fun _ => cut n (rowsOf F) q t)).symm

theorem diagonal_mass (n : ℕ) [NeZero n] (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (qn : 0 ≤ q) (t : ℝ) (I : Finset (Fin p)) :
    Tiles.fullMass I (fun _ => cut n (rowsOf F) q t) (gaussianWave P I κ) =
      diagonal n (rowsOf F) q t I := by
  have hh := probe_full (I:=I) n kp law fac qn 0 0 0 0 t
  rw [probe_zero (population_safe law.std fac)] at hh
  have eq : probeWave n P F q t I κ 0 0 0 0 = gaussianWave P I κ := by
    funext u x v
    simp [probeWave,probeShift,chart_center n law.std fac,Uniform.Cubic.pair]
  rw [eq] at hh
  exact hh.symm

end HD44.Six.Counts.SparseRank.Pop
