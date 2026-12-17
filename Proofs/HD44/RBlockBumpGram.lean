import HD44.RBlockBumpLinear
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Tilt.Jet
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y D : Rows n p}
variable {q c T U V r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop}
variable {x₀ : Arr p}

namespace Block

lemma normalGram_zero (eq : scatterAt Y x₀ = gram D) (r : ℝ) (i j : Fin p) :
    normalGram Y D x₀ i j (0,r) = gram D i j / (columnNorm D i * columnNorm D j) := by
  simp only [normalGram,localGram,add_zero,eq]

lemma normalGram_diag (eq : scatterAt Y x₀ = gram D) (sd : safe D) (r : ℝ) (i : Fin p) :
    normalGram Y D x₀ i i (0,r) = 1 := by
  have dp := diag_pos eq sd i
  rw [eq] at dp
  rw [normalGram_zero eq,norm_gram,Real.mul_self_sqrt dp.le,div_self dp.ne']

lemma normalGram_affine (Y D : Rows n p) (x₀ : Arr p) (r : ℝ) (i j : Fin p) :
    normalGram Y D x₀ i j =
      (fun _ : Spec p => normalGram Y D x₀ i j (0,r)) + ⇑(slope D i j) := by
  funext u
  change normalGram Y D x₀ i j u = normalGram Y D x₀ i j (0,r) +
    (17/mu n p ^ 2/(columnNorm D i*columnNorm D j)) * (u.1 (i,j) + u.1 (j,i))
  simp only [normalGram,localGram,add_zero,scatterAt,Pi.add_apply,Pi.zero_apply]
  ring

lemma normalGram_price (eq : scatterAt Y x₀ = gram D)
    (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (qp : 0 < q) (r : ℝ) (i j : Fin p) :
    Priced (axis n p q) (0,r) q 68 (normalGram Y D x₀ i j) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [normalGram_affine Y D x₀ r]
    exact contDiffAt_const.add (slope D i j).contDiff.contDiffAt
  · have h := norm_prod_pos nl i j
    rw [normalGram_zero eq,abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
    exact gram_abs nl i j
  · intro ws ne good _
    rw [normalGram_affine Y D x₀ r,Level.add (g:=⇑(slope D i j)) contDiffAt_const
      (slope D i j).contDiff.contDiffAt,Level.const ne,zero_add]
    exact Level.linear (slope D i j) (by positivity) ne good (slope_abs nl qp i j)

def ratio (p : ℕ) (r : ℝ) : Spec p →L[ℝ] ℝ := r⁻¹ • ContinuousLinearMap.snd ℝ (Arr p) ℝ

lemma ratio_one (p : ℕ) (rp : 0 < r) : ratio p r (0,r) = 1 := inv_mul_cancel₀ rp.ne'

lemma ratio_price (n p : ℕ) [NeZero n] (qp : 0 < q) (qr : q ≤ r) :
    Priced (axis n p q) (0,r) q 1 ⇑(ratio p r) := by
  have rp := qp.trans_le qr
  refine ⟨zero_le_one, (ratio p r).contDiff.contDiffAt, by rw [ratio_one p rp,abs_one], ?_⟩
  intro ws ne good _
  apply Level.linear (ratio p r) (by positivity) ne good
  rintro a ⟨v,rfl⟩
  cases v with
  | none =>
    change |r⁻¹ * q⁻¹| ≤ 1/q^2
    rw [abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le qp qr) (inv_nonneg.mpr qp.le)
      |>.trans_eq (by ring) : 1/r * q⁻¹ ≤ 1/q^2) |>.trans' (by rw [one_div])
  | some v =>
    change |r⁻¹ * 0| ≤ 1/q^2
    rw [mul_zero,abs_zero]
    positivity

end Block

end HD44.Six.Counts.SparseRank.TrialPoly
