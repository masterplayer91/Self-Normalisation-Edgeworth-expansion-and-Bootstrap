import HD44.WXAmplitude
import HD44.WXContractMass
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

open Uniform.Cubic (selectSigns select_abs signB orthant outside)
variable {d : Vec p}


def jointScale (I : Finset (Fin p)) (x v : I → ℝ) := 1+len I x+len I v

theorem jointScale_one (I : Finset (Fin p)) (x v : I → ℝ) : 1 ≤ jointScale I x v :=
  (le_add_of_nonneg_right (show 0 ≤ len I x from sqrt_nonneg _)).trans
    (le_add_of_nonneg_right (sqrt_nonneg _))

theorem jointScale_pos (I : Finset (Fin p)) (x v : I → ℝ) : 0 < jointScale I x v :=
  zero_lt_one.trans_le (jointScale_one I x v)

theorem jointScale_mem (n : ℕ) [NeZero n] (ne : I.Nonempty) (x v : I → ℝ) :
    (jointScale I x v)⁻¹ • x ∈ innerBall n I 1 ∧
    (jointScale I x v)⁻¹ • v ∈ innerBall n I 1 := by
  let h := jointScale I x v
  have hp : 0 < h := jointScale_pos I x v
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have le : 1 ≤ 1*√(I.card:ℝ)*√(Dsize n p) := by
    rw [one_mul]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr ku) (Real.one_le_sqrt.mpr size_lb)
  have g (y : I → ℝ) (b : len I y ≤ h) : h⁻¹ • y ∈ innerBall n I 1 := by
    apply le_trans _ le
    apply le_of_sq_le_sq _ zero_le_one
    rw [Uniform.Cubic.len_sq]
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum]
    rw [←Uniform.Cubic.len_sq,←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hp.le) (sqrt_nonneg _))
      ((inv_mul_le_iff₀ hp).2 (by rw [mul_one];exact b)) 2
  have sx : 0 ≤ len I x := sqrt_nonneg _
  have sv : 0 ≤ len I v := sqrt_nonneg _
  exact ⟨g _ (by unfold h jointScale;linarith),g _ (by unfold h jointScale;linarith)⟩

theorem extend_scale (I : Finset (Fin p)) (v : I → ℝ) (h : ℝ) :
    extendI I (h • v) = h • extendI I v := by
  funext i
  by_cases hi : i ∈ I <;> simp [extendI,hi]

theorem amp_smul (Y : Rows n p) (I : Finset (Fin p)) (s θ : Vec p)
    (v : I → ℝ) (h : ℝ) (i : Fin n) :
    amp Y I s (h • θ) (h • v) i = (h:ℂ)*amp Y I s θ v i := by
  have e (d : Vec p) : Uniform.Cubic.frequency Y (signDir s (h • d)) 1 i =
      h * Uniform.Cubic.frequency Y (signDir s d) 1 i := by
    simp only [Uniform.Cubic.frequency,Uniform.Cubic.project,signDir,Pi.smul_apply,smul_eq_mul,
      mul_assoc,←mul_sum]
    ring
  rw [amp,extend_scale,e,e,amp,Uniform.Cubic.pair,Uniform.Cubic.pair]
  push_cast
  ring

theorem amp_scale (Y : Rows n p) (I : Finset (Fin p)) (s : Vec p) (κ : ℝ)
    (x v : I → ℝ) (i : Fin n) :
    let h := jointScale I x v
    amp Y I s (canonicalTilt Y I s κ x) v i =
      (h:ℂ) * amp Y I s (canonicalTilt Y I s κ (h⁻¹ • x)) (h⁻¹ • v) i := by
  intro h
  have hp : 0 < h := jointScale_pos I x v
  rw [map_smul,amp_smul,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hp.ne',
    Complex.ofReal_one,one_mul]

end HD44.Six.Counts.SparseRank.Tiles
