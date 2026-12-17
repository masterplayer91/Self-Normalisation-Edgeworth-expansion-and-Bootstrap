import HD44.WBaseDef
import HD44.ObsPolySigns
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open TrialPoly (innerBall ball_meas)
open Winner (freq)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ T q t G R η : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}

open Osc.Cubic.Observed (piece blockEvent)

theorem base_piece (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (u : I → Bool) :
    {z : Vec n | ∀ i ∈ I, boundAt (trim Y) q t i <
      selectSigns I u i * (∑ l,z l * trim Y l i)/√(n:ℝ)} =
      piece (trim Y) (fun j => cut n (trim Y) q t*√(gram (trim Y) j j)) 0 0 u := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  ext z
  simp only [Set.mem_setOf_eq,piece,Subtype.forall]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp only [selectSigns,Osc.Cubic.Observed.threshold,dif_pos hi,Pi.zero_apply,zero_add,
    sub_zero,add_zero,boundAt,Uniform.Cubic.signB,norm_gram,
    div_lt_div_iff_of_pos_right (sqrt_pos.mpr np)]
  split <;> simp

theorem signed_base_sum (h : Tilt.Central n (trim Y) q η T t) (I : Finset (Fin p)) :
    (∑ u : I → Bool, (freq n).real {z | ∀ i ∈ I, boundAt (trim Y) q t i <
      selectSigns I u i * (∑ l,z l * trim Y l i)/√(n:ℝ)}) =
      diagonal n (trim Y) q t I := by
  have a := Osc.Cubic.Observed.signed_sum (trim Y) I (gram (trim Y)) 0 0
    (h.gate.qp.trans h.interior)
  simp_rw [base_piece]
  refine a.symm.trans ?_
  unfold diagonal hits blockEvent
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  have cp : 0 < columnNorm (trim Y) i :=
    lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (h.gate.safeX i))
  rw [norm_gram] at cp
  simp only [linCol,Pi.zero_apply,add_zero,abs_div,abs_of_pos cp,
    lt_div_iff₀ cp,norm_gram]

end HD44.Six.Counts.SparseRank.Tiles
