import HD44.RDensityLocalMeasure
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι] {l : Labels ι p} {a : Fin p → ι → ℝ}
variable {x : I → ℝ}

theorem fitted_meas (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (σ : ℝ) (u : I → Bool) :
    Measurable (fittedDensity Y l a ν I σ u) := by
  have m (j : Fin p) : Measurable (fun w => faceScore Y l a (selectSigns I u) w j) := by
    have mf := Counts.SparseRank.fit_meas Y j
    have mr := realized_meas Y l
    unfold faceScore poly
    fun_prop
  have h : Measurable (fun z : (I → ℝ) × Vec n =>
      ∏ j : I,normalDensity σ (faceScore Y l a (selectSigns I u) z.2 j - extendI I z.1 j)) := by
    have e (j : Fin p) := Uniform.Cubic.extend_meas I j
    unfold normalDensity
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν:=(sample ν n).restrict (chart Y l 51))).measurable

/-- A real tilt collinear with the spatial point has squared norm kD
and pays the full radial distance times √k√D. -/
theorem spatial_tilt (n : ℕ) [NeZero n] (lp : 0 < len I x) :
    ∃ θ : Vec p, On θ I ∧ (∑ j,θ j^2 = 1*((I.card:ℝ)*Dsize n p)) ∧
      (∑ j,θ j*extendI I x j) = √(I.card:ℝ)*√(Dsize n p)*len I x := by
  let r := √(I.card:ℝ)*√(Dsize n p)
  have r2 : r^2 = (I.card:ℝ)*Dsize n p := by
    unfold r
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (zero_le_one.trans size_lb)]
  have l2 : (∑ j,extendI I x j^2) = (len I x)^2 := (Real.sq_sqrt (by positivity)).symm
  refine ⟨fun j => r / len I x * extendI I x j,?_,?_,?_⟩
  · intro j hj
    simp [extendI,hj]
  · simp only [mul_pow,←Finset.mul_sum,l2,div_pow,r2]
    rw [div_mul_cancel₀ _ (by positivity),one_mul]
  · simp only [mul_assoc,←sq,←Finset.mul_sum,l2]
    rw [sq,←mul_assoc,div_mul_cancel₀ _ lp.ne',←mul_assoc]

theorem spatial_prefactor (sp : 0 < σ) (su : σ ≤ 1)
    (tp : ∑ j,θ j^2 ≤ 1*((I.card:ℝ)*Dsize n p))
    (tx : (∑ j,θ j*extendI I x j) = √(I.card:ℝ)*√(Dsize n p)*len I x)
    (v : I → ℝ) :
    ‖prefactor I θ (extendI I x) σ v‖ ≤
      exp (((I.card:ℝ)*Dsize n p) - √(I.card:ℝ)*√(Dsize n p)*len I x) * gau σ I v := by
  rw [prefactor,Complex.norm_exp,Uniform.Cubic.pair,gau,←exp_add,exp_le_exp]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,tx]
  have sn : 0 ≤ ∑ j,θ j^2 := by positivity
  linarith only [sn,tp,mul_le_mul_of_nonneg_right (show σ^2 ≤ 1 by nlinarith) sn,
    mul_nonneg (sq_nonneg σ) (sq_nonneg (len I v))]

end HD44.Six.Counts.SparseRank.Tiles
