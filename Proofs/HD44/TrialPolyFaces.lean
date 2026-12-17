import HD44.TrialPolyCharges
import HD44.FittedOrthants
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
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)
abbrev Coord (p : ℕ) := Fin p × Fin p
abbrev Arr (p : ℕ) := Coord p → ℝ
abbrev Term (p : ℕ) :=
  (Fin 1 → Coord p) ⊕ (Fin 2 → Coord p) ⊕ (Fin 3 → Coord p)
abbrev Score (p : ℕ) := Fin p → Arr p → ℝ

def covar (a : Coord p) := Slot.cov a.1 a.2
def direction (Y : Rows n p) (ξ : Vec n) : Arr p :=
  fun a => fitSlot Y ξ (covar a)
def labels (p : ℕ) : Labels (Term p) p
  | .inl a => ![some (a 0), none, none]
  | .inr (.inl a) => ![some (a 0), some (a 1), none]
  | .inr (.inr a) => ![some (a 0), some (a 1), some (a 2)]

def coefficients (n : ℕ) (f : Score p) (j : Fin p) : Term p → ℝ
  | .inl a => √(Dsize n p)*entryD (f j) 0 1 a / 34
  | .inr (.inl a) => √(Dsize n p)*entryD (f j) 0 2 a / (2*34^2)
  | .inr (.inr a) => √(Dsize n p)*entryD (f j) 0 3 a / (6*34^3)

def face (Y : Rows n p) (f : Score p) :=
  faceThreshold Y (labels p) (coefficients n f) (fun j => f j 0)

variable {f : Score p}

theorem expand (f : Score p) (j : Fin p) (Y : Rows n p) (ξ : Vec n) :
    poly (coefficients n f j) (realized Y (labels p) ξ) =
      √(Dsize n p) * (
        (∑ u : Fin 1 → Coord p,entryD (f j) 0 1 u * ∏ i,direction Y ξ (u i)) +
        (∑ u : Fin 2 → Coord p,entryD (f j) 0 2 u * ∏ i,direction Y ξ (u i))/2 +
        (∑ u : Fin 3 → Coord p,entryD (f j) 0 3 u * ∏ i,direction Y ξ (u i))/6) := by
  unfold poly
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,←add_assoc,mul_add,mul_add,
      Finset.sum_div,Finset.sum_div]
  simp only [mul_sum]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
  all_goals
    apply sum_congr rfl
    intro u _
    simp [coefficients,realized,labels,atomValue,Fin.prod_univ_succ,direction,fitSlot,covar]
    ring

theorem face_cubic (hf : ContDiffAt ℝ 4 (f j) 0) (Y : Rows n p) (ξ : Vec n) :
    cubic (fun v : ℝ => f j (v • direction Y ξ)) = face Y f j ξ := by
  rw [line_cubic hf,face,faceThreshold,shift,expand,mul_div_cancel_left₀ _
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le size_lb)).ne']
  ring

theorem face_meas (Y : Rows n p) (f : Score p) (j : Fin p) :
    Measurable (face Y f j) := by
  have m := HD44.Six.Uniform.Cubic.realized_meas Y (labels p)
  unfold face faceThreshold shift poly
  fun_prop

theorem face_moved (Y : Rows n p) (f : Score p) (q H V s : ℝ) :
    moved Y q H V s (face Y f) =
      faceThreshold Y (labels p) (coefficients n f) (fun j => f j 0+s*columnShift Y q H V j) := by
  funext j ξ
  unfold moved face faceThreshold
  ring

end HD44.Six.Counts.SparseRank.TrialPoly
