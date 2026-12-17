import HD44.TrialPolyHorizontal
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

/-- The loss constants are monotone in the aggregate cost of the rank. -/
theorem maj_mono (an : 0 ≤ A) (bn : 0 ≤ B) (bc : B ≤ C) (k : ℕ) :
    Frame.invMajor A B k ≤ Frame.invMajor A C k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have cn := bn.trans bc
    have mb := Frame.inv_nn an bn k
    have mc := Frame.inv_nn an cn k
    rw [Frame.invMajor,Frame.invMajor]
    gcongr

theorem loss_mono (an : 0 ≤ A) (bn : 0 ≤ B) (bc : B ≤ C) (k : ℕ) :
    Frame.loss A B k ≤ Frame.loss A C k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have cn := bn.trans bc
    have mb := Frame.inv_nn an bn k
    have mc := Frame.inv_nn an cn k
    have hb := Frame.loss_nn an bn k
    have hc := Frame.loss_nn an cn k
    have mi := maj_mono an bn bc k
    rw [Frame.loss,Frame.loss]
    gcongr

theorem horizontal_pos (d : Frame (Option ι) (E × ℝ)) (y : E × ℝ) (k : ℕ)
    (g : E × ℝ → ℝ) : 0 ≤ horizontal d y k g :=
  sum_nonneg fun _ _ => d.pos y _ _ _

theorem first_mono (d : Frame (Option ι) (E × ℝ)) (y : E × ℝ) (k : ℕ)
    (R g : E × ℝ → ℝ) (an : 0 ≤ A) (bn : 0 ≤ B) (bc : B ≤ C) :
    firstBudget d y k A B R g ≤ firstBudget d y k A C R g := by
  have cn := bn.trans bc
  have mb := Frame.inv_nn an bn k
  have mc := Frame.inv_nn an cn k
  have hb := Frame.loss_nn an bn k
  have hc := Frame.loss_nn an cn k
  have mi := maj_mono an bn bc k
  have li := loss_mono an bn bc k
  have hr := horizontal_pos d y k R
  have hg := horizontal_pos d y k g
  have h := d.pos y (k+1) true g
  unfold firstBudget
  gcongr

def scaleFactor (A C : ℝ) (k : ℕ) :=
  (3:ℝ)^k * ((3:ℝ)^k * Frame.invMajor A C k)

def allowance (A C H T : ℝ) (k : ℕ) :=
  √T * Frame.loss A C k * (H + scaleFactor A C k * H * C)

/-- This bound is independent of the ratio √D/q. -/
theorem scalar_budget {V Rj Gj G : ℝ} (an : 0 ≤ A) (cn : 0 ≤ C)
    (hn : 0 ≤ H) (qp : 0 < q) (vp : 0 < V) (loc : q^2 ≤ T*V) (k : ℕ)
    (rn : 0 ≤ Rj)
    (out : q * G ≤ H) (act : V * Gj ≤ H * q) (rank : V * Rj ≤ C * q^2) :
    √V * (Frame.loss A C k * (Gj + scaleFactor A C k * G * Rj)) ≤
      allowance A C H T k := by
  have ln := Frame.loss_nn an cn k
  have sf : 0 ≤ scaleFactor A C k := by
    have i := Frame.inv_nn an cn k
    unfold scaleFactor
    positivity
  have hq : q ≤ √T * √V := by
    have tn := nonneg_of_mul_nonneg_left ((sq_nonneg q).trans loc) vp
    rw [← Real.sqrt_mul tn,← Real.sqrt_sq qp.le]
    exact sqrt_le_sqrt loc
  have gr : V * G * Rj ≤ H * C * q := by
    apply le_of_mul_le_mul_right _ qp
    calc
      _ = (q * G) * (V * Rj) := by ring
      _ ≤ H * (C * q^2) := mul_le_mul out rank (mul_nonneg vp.le rn) hn
      _ = _ := by ring
  unfold allowance
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr vp)
  calc
    _ = Frame.loss A C k * (V * Gj + scaleFactor A C k * (V * G * Rj)) := by
      rw [mul_comm _ (√V),←mul_assoc,Real.mul_self_sqrt vp.le];ring
    _ ≤ Frame.loss A C k * (H*q + scaleFactor A C k * (H*C*q)) := by gcongr
    _ = Frame.loss A C k * (H + scaleFactor A C k * H * C) * q := by ring
    _ ≤ Frame.loss A C k * (H + scaleFactor A C k * H * C) * (√T * √V) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by ring

end HD44.Six.Counts.SparseRank.TrialPoly
