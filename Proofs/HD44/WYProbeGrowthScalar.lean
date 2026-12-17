import HD44.WYProbeGrowthHom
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

/-- Nonuniform control is sufficient for integrating each individual row.
Joint degree-nine homogenization reduces the statement to a single
compact ball containing every normalized spatial and frequency pair. -/
theorem probePack_bound (Y : Rows n p) (q t : ℝ) (ne : I.Nonempty) (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : I → Bool) (i j : Fin n) (x v : I → ℝ),
      ‖probePack Y q t I κ x v 1 u i j‖ ≤ C^I.card * (1+len I x+len I v)^9 := by
  have compact := ((Inner.compact_ball n I 1).prod (Inner.compact_ball n I 1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  obtain ⟨C,hc⟩ := compact.exists_bound_of_continuousOn
    (probePack_cont Y q t I κ).continuousOn
  refine ⟨max 1 C,zero_le_one.trans (le_max_left _ _),?_⟩
  intro u i j x v
  let h := jointScale I x v
  have hp : 0 < h := jointScale_pos I x v
  have hr : h⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨inv_nonneg.mpr hp.le,inv_le_one_of_one_le₀ (jointScale_one I x v)⟩
  let z := probePack Y q t I κ (h⁻¹ • x) (h⁻¹ • v) h⁻¹
  have h0 : ‖z‖ ≤ C := hc ((h⁻¹ • x,h⁻¹ • v),h⁻¹) ⟨jointScale_mem n ne x v,hr⟩
  have h1 : ‖z u i j‖ ≤ C := (norm_le_pi_norm (z u i) j).trans
    ((norm_le_pi_norm (z u) i).trans ((norm_le_pi_norm z u).trans h0))
  unfold z at h1
  rw [probePack_scale,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),inv_pow,inv_mul_le_iff₀ (pow_pos hp _),mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) ne.card_pos.ne')) (pow_nonneg hp.le _))

theorem probe_growth (Y : Rows n p) (q t : ℝ) (ne : I.Nonempty) (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : I → Bool) (i j : Fin n) (x v : I → ℝ),
      let s := selectSigns I u
      let θ := canonicalTilt Y I s κ x
      let a := amp Y I s θ v
      let z := MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1
      let P := scatter1 Y z
      let Q := scatter2 Y z
      let H := C^I.card * (1+len I x+len I v)^9
      ‖c4 (a i) (P i) (Q i i)‖ ≤ H ∧
      ‖c33 (a i) (a j) (P i) (P j) (Q i j + Q j i)‖ ≤ H ∧
      ‖c22 (a i) (P i) (Q i i)‖ ≤ H := by
  obtain ⟨C,cn,h⟩ := probePack_bound Y q t ne κ
  refine ⟨C,cn,?_⟩
  intro u i j x v
  simpa only [probePack,probeTriple,Complex.ofReal_one,one_pow,one_mul,Prod.norm_def,max_le_iff]
    using h u i j x v

end HD44.Six.Counts.SparseRank.Tiles
