import HD44.RInterOutputMixed
import HD44.TrialPolyFloor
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

variable {i : ι} {y : (ι → ℝ) × ℝ} {J : ι → ℝ} {nn : ∀ u, 0 ≤ J u} {a c L : ℝ}

/-- Majorant at a single derivative depth, simultaneous in the total
and horizontal prices. -/
def outputLayer (C T : ℝ) (k : ℕ) :=
  scalePrice k + 5 * (T * mixedPrice C T k) + mixedPrice C T k

theorem output_algebra (loc : Location n p q T) {U : ℝ} (un : 0 ≤ U)
    (h : Dsize n p * U ≤ mixedPrice C T k * q) :
    q * (q⁻¹ * scalePrice k + 5 * U) ≤ outputLayer C T k ∧
    Dsize n p * U ≤ outputLayer C T k * q := by
  have dp : 0 < Dsize n p := zero_lt_one.trans_le size_lb
  have mn := nonneg_of_mul_nonneg_left ((mul_nonneg dp.le un).trans h) loc.sp
  have tp := zero_lt_one.trans_le loc.Ap
  have qu : q * U ≤ T * mixedPrice C T k := by
    apply le_of_mul_le_mul_left _ dp
    calc
      _ = q * (Dsize n p * U) := by ring
      _ ≤ q * (mixedPrice C T k * q) := mul_le_mul_of_nonneg_left h loc.sp.le
      _ = mixedPrice C T k * q^2 := by ring
      _ ≤ mixedPrice C T k * (T * Dsize n p) := mul_le_mul_of_nonneg_left loc.up mn
      _ = _ := by ring
  unfold outputLayer
  constructor
  · rw [mul_add,←mul_assoc,mul_inv_cancel₀ loc.sp.ne',one_mul,mul_left_comm q]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left qu (by norm_num))).trans
      (le_add_of_nonneg_right mn)
  · refine h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ?_) loc.sp.le)
    exact add_nonneg (scalePrice_nn _) (by positivity)

theorem output_layer_cost (loc : Location n p q T) (hJ : J i ≤ 4) (nn : ∀ u, 0 ≤ J u)
    (ha : 0 ≤ a) (au : a ≤ 34) (hr : |y.2| ≤ C*q)
    (hl : 1/2 ≤ c + a / Dsize n p * y.1 i) (hu : c + a / Dsize n p * y.1 i ≤ 2) (k : ℕ) :
    let d := frame q J nn
    let F := fittedDifference i c a (Dsize n p) y
    q * d.cost y (k+1) true F ≤ outputLayer C T k ∧
      Dsize n p * horizontal d y k F ≤ outputLayer C T k * q := by
  let d := frame q J nn
  let L := Dsize n p
  let g := fittedScale i c a L
  let F := fittedDifference i c a L y
  let U := fun z : (ι → ℝ) × ℝ => a / L / 2 * (z.2 * (g z)⁻¹)
  let V := fun z => q⁻¹ * g z
  have hp := (by norm_num : (0:ℝ) < 1/2).trans_le hl
  have step := diagonal_cost (y:=y) (F:=F) (U:=U) (V:=V) hJ q nn
    (by simpa [frame,d,F,L,V,g] using output_near hp (d.axis none))
    (by simpa [frame,d,F,L,U,g,basisVec] using output_near hp (d.axis (some i)))
    (by intro u h; simpa [frame,d,F,L,basisVec,h] using output_near hp (d.axis (some u))) k
  have sc : d.cost y k true V ≤ q⁻¹ * scalePrice k := by
    unfold V
    rw [scale_cost _ _ _ _ _ (fitted_smooth hp),abs_of_pos (inv_pos.mpr loc.sp)]
    exact mul_le_mul_of_nonneg_left (fitted_cost hJ q nn size_lb ha au hl hu k)
      (inv_pos.mpr loc.sp).le
  have mx := output_algebra loc (d.pos y k true U) (mixed_cost loc hJ nn ha au hr hl hu k)
  change q * d.cost y (k+1) true F ≤ _ ∧ Dsize n p * horizontal d y k F ≤ _
  rw [step.1]
  refine ⟨(mul_le_mul_of_nonneg_left (step.2.trans ?_) loc.sp.le).trans mx.1,mx.2⟩
  rw [show F y = 0 from sub_self _,abs_zero,zero_add]
  exact add_le_add sc le_rfl

end HD44.Six.Counts.SparseRank.TrialPoly
