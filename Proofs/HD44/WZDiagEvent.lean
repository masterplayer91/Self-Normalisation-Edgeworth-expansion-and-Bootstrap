import HD44.WZDiagEventBase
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

theorem diag_translated_piece (Y : Rows n p) (q t : ℝ) (i : Fin n) (hn : 0 ≤ h)
    (u : I → Bool) (y : ℝ) :
    let L := perturb (trim Y) i h
    {z : Vec n | (fun l => z l + if l=i then √h*y else 0) ∈
      piece (trim Y) (fun j => cut n L q t * columnNorm L j) 0 0 u} =
    {z : Vec n | ∀ j : I, boundAt (trim Y) q t j <
      selectSigns I u j * (∑ l,z l * trim Y l j)/√(n:ℝ) + Diag.offset Y q t I i h u y j} := by
  intro L
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp := sqrt_pos.mpr np
  have eq (z : Vec n) (j : Fin p) :
      (∑ l, (z l + if l=i then √h*y else 0) * trim Y l j) =
      (∑ l, z l * trim Y l j) + √h*y*trim Y i j := by
    simp [add_mul,sum_add_distrib,ite_mul]
  have shift (a b r s : ℝ) : b < r + s ↔
      a < r/√(n:ℝ) + (s/√(n:ℝ) - (b/√(n:ℝ) - a)) := by
    rw [←div_lt_div_iff_of_pos_right dp,add_div]
    constructor <;> intro v <;> linarith
  ext z
  simp only [piece,Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  simp only [eq,Osc.Cubic.Observed.threshold,selectSigns,dif_pos j.property,Pi.zero_apply,zero_add,add_zero,sub_zero,
    Diag.offset,diag_chart Y q t i hn,boundAt,Uniform.Cubic.signB]
  cases hu : u j <;> simp only [Bool.false_eq_true,if_true,if_false,one_mul,neg_one_mul,neg_add]
  · exact shift _ _ _ _
  · exact shift _ _ _ _

theorem diag_event (_mn : 0 ≤ M) (_kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (_io : I.card ≤ order n p)
    (qn : 0 ≤ q) (t : ℝ) (i : Fin n) (hn : 0 ≤ h) :
    diagNode (trim Y) q t i h I =
      ∑ u : I → Bool, ∫ y : ℝ, (freq n).real {z | ∀ j : I,
        boundAt (trim Y) q t j < selectSigns I u j * (∑ l,z l * trim Y l j)/√(n:ℝ) +
          Diag.offset Y q t I i h u y j} ∂gaussianReal 0 1 := by
  let L := perturb (trim Y) i h
  let a := fun j => cut n L q t * columnNorm L j
  have sd := diag_safe _ (r.valid law.std cl) i hn
  rw [diagNode,diag_partition L sd qn t I]
  apply sum_congr rfl
  intro u _
  have aux := augmented_event i hn _ (piece_meas (trim Y) a 0 0 u)
  rw [diag_scaled_piece] at aux
  refine aux.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [diag_translated_piece Y q t i hn u y]

end HD44.Six.Counts.SparseRank.Tiles
