import HD44.WYScaleAmp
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


def coefGrowth (B κ : ℝ) := B*((2/κ)^2 + 1 + 1)

theorem coefGrowth_nn (bn : 0 ≤ B) (κ : ℝ) : 0 ≤ coefGrowth B κ := by
  unfold coefGrowth
  positivity

/-- The fallback map is zero, so both bounds hold even when the selected
covariance equation cannot be solved. -/
theorem canonicalTilt_control (Y : Rows n p) (I : Finset (Fin p)) (s : Vec p)
    (κ : ℝ) (x : I → ℝ) :
    On (canonicalTilt Y I s κ x) I ∧
      ∑ j,(canonicalTilt Y I s κ x j)^2 ≤ (2/κ)^2 * ∑ j : I,x j^2 := by
  unfold canonicalTilt
  split
  · rename_i h
    exact ⟨(h.choose_spec x).1,(h.choose_spec x).2.2⟩
  · refine ⟨fun _ _ => rfl,?_⟩
    simp only [ContinuousLinearMap.zero_apply,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sum_const_zero]
    positivity

theorem faceCoef_smul (n : ℕ) (a : Fin p → ι → ℝ) (θ d : Vec p)
    (h : ℝ) (i : ι) :
    MarkLF.faceCoef n a (h • θ) (h • d) 1 i =
      (h:ℂ)*MarkLF.faceCoef n a θ d 1 i := by
  have e (z : Vec p) : contract a (h • z) 1 (√(Dsize n p)) i =
      h * contract a z 1 (√(Dsize n p)) i := by
    simp only [contract,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
    ring
  rw [MarkLF.faceCoef,e,e,MarkLF.faceCoef,Uniform.Cubic.pair,Uniform.Cubic.pair]
  push_cast
  ring

theorem faceCoef_scale (Y : Rows n p) (I : Finset (Fin p)) (s : Vec p) (κ : ℝ)
    (x v : I → ℝ) (a : Fin p → ι → ℝ) (i : ι) :
    let h := jointScale I x v
    MarkLF.faceCoef n a (canonicalTilt Y I s κ x) (extendI I v) 1 i = (h:ℂ) *
      MarkLF.faceCoef n a (canonicalTilt Y I s κ (h⁻¹ • x)) (extendI I (h⁻¹ • v)) 1 i := by
  intro h
  have hp : 0 < h := jointScale_pos I x v
  rw [map_smul,extend_scale,faceCoef_smul,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hp.ne',
    Complex.ofReal_one,one_mul]

theorem coef_growth (ne : I.Nonempty) (bn : 0 ≤ B)
    (ca : ∀ j, ∑ i,|coefficients n (TrialPoly.chart Y q t) j i| ≤ B)
    (κ : ℝ) (u : I → Bool) (x v : I → ℝ) :
    (∑ i, ‖MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t))
      (canonicalTilt Y I (selectSigns I u) κ x) (extendI I v) 1 i‖) ≤
    coefGrowth B κ * (I.card:ℝ) * (1 + len I x + len I v) := by
  let h := jointScale I x v
  let a := coefficients n (TrialPoly.chart Y q t)
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ (h⁻¹ • x)
  have hp : 0 < h := jointScale_pos I x v
  obtain ⟨hx,hv⟩ := jointScale_mem n ne x v
  obtain ⟨ht,tp⟩ := canonicalTilt_control Y I s κ (h⁻¹ • x)
  have th : ∑ j,θ j^2 ≤ (2/κ)^2 * ((I.card:ℝ)*Dsize n p) := by
    simpa only [one_pow,mul_one] using tp.trans (ball_room κ hx)
  obtain ⟨d,hd,unit,e⟩ := contract_direction (n:=n) ne (h⁻¹ • v)
  have vb : len I (h⁻¹ • v) ≤ 1*√(I.card:ℝ)*√(Dsize n p) := hv
  have w := MarkLF.face_mass (θ:=θ) (y:=len I (h⁻¹ • v)) a bn zero_le_one (sq_nonneg (2/κ)) ht th hd unit
    (sqrt_nonneg _) vb ca
  rw [e a θ] at w
  have eq (i : TrialPoly.Term p) :
      ‖MarkLF.faceCoef n a (canonicalTilt Y I s κ x) (extendI I v) 1 i‖ =
      h * ‖MarkLF.faceCoef n a θ (extendI I (h⁻¹ • v)) 1 i‖ := by
    rw [faceCoef_scale Y I s κ x v a i,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (jointScale_pos I x v)]
  change (∑ i,‖MarkLF.faceCoef n a (canonicalTilt Y I s κ x) (extendI I v) 1 i‖) ≤
    coefGrowth B κ * I.card * h
  simp_rw [eq]
  rw [←mul_sum,mul_comm h]
  exact mul_le_mul_of_nonneg_right w hp.le

end HD44.Six.Counts.SparseRank.Tiles
