import HD44.RInterOutputPrice
import HD44.TrialPolyDual
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

variable {y : Spec p} {J : Coord p → ℝ} {nn : ∀ i, 0 ≤ J i}

theorem fitted_affine (Y : Rows n p) (j : Fin p) (z : Spec p) :
    scatterAt Y z.1 j j / (n:ℝ) =
      gram (trim Y) j j / (n:ℝ) + (34 / Dsize n p) * z.1 (j,j) := by
  rw [scatterAt,←mu_sq]
  ring


theorem output_eq_difference (Y : Rows n p) (q t : ℝ) (j : Fin p) (x₀ : Arr p) :
    output Y q t j x₀ = fittedDifference (j,j) (gram (trim Y) j j / (n:ℝ)) 34 (Dsize n p)
      (x₀,level Y q t x₀) := by
  funext z
  have hx := fitted_affine Y j (x₀,level Y q t x₀)
  simp only at hx
  simp only [output,chart,fittedDifference,fittedScale,←fitted_affine Y j z,←hx,
    sqrt_div' _ (Nat.cast_nonneg n),mul_div_assoc,level]

theorem output_cost (loc : Location n p q T) (hJ : J (j,j) ≤ 4)
    (hr : |level Y q t x₀| ≤ C*q)
    (hl : 1/2 ≤ scatterAt Y x₀ j j / (n:ℝ)) (hu : scatterAt Y x₀ j j / (n:ℝ) ≤ 2)
    (k : ℕ) (hk : k ≤ 3) :
    let d := frame q J nn
    let y := (x₀,level Y q t x₀)
    q * d.cost y (k+1) true (output Y q t j x₀) ≤ outputPrice C T ∧
      Dsize n p * horizontal d y k (output Y q t j x₀) ≤ outputPrice C T * q := by
  let y := (x₀,level Y q t x₀)
  rw [output_eq_difference]
  exact difference_cost (nn:=nn) (y:=y) loc hJ (by norm_num) le_rfl hr
    (hl.trans_eq (fitted_affine Y j y)) ((fitted_affine Y j y).symm.trans_le hu) k hk

theorem marking_diagonal {l : Fin p} {a : ℝ} (ha : 0 ≤ a)
    (hw : a * (ω.w l + if l=j then 1 else 0) ≤ 1) :
    marking covar l a (j,j) ≤ 4 := by
  have h : a * (if l = j then (1:ℝ) else 0) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ω.nn l)) ha).trans hw
  have eq : ∀ k : Fin 4, (covar (j,j)).lab k = j := by intro k; fin_cases k <;> rfl
  rw [marking]
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  simp only [eq_comm (a:=j)]
  linarith only [h]

end HD44.Six.Counts.SparseRank.TrialPoly
