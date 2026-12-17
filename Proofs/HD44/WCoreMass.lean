import HD44.WCoreTaylor
import HD44.BlockLength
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

/-- For a nonempty block and a sufficiently small global rate, the
inner frequency ball lies strictly inside the low-frequency cutoff. -/
theorem innerBall_subset_low (ne : I.Nonempty) (cp : 0 < c₀)
    (rate : goalRate n p < (exp (H/c₀+1) ^ 2)⁻¹) :
    innerBall n I H ⊆ (Uniform.Cubic.outside n I c₀)ᶜ := by
  have sz := Osc.size_of_rate rate
  have h : H < c₀*Dsize n p := by
    rw [mul_comm]
    exact (div_lt_iff₀ cp).mp (by linarith only [sz])
  have kp : 0 < (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  intro v hv
  change len I v ≤ _ at hv
  change ¬ _ ≤ len I v
  apply not_le.mpr
  refine lt_of_le_of_lt hv ?_
  have e := mul_lt_mul_of_pos_right h (show 0 < √(I.card:ℝ)*√(Dsize n p) by positivity)
  rw [mul_assoc H]
  apply e.trans_eq
  rw [pow_succ,sq_sqrt dp.le]
  ring

def coreDensity (Y : Rows n p) (q t : ℝ) (s θ x : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (σ H : ℝ) :=
  (∫ v in innerBall n I H, prefactor I θ x σ v * coreTaylor Y q t s θ ν I v) /
    ((2*Real.pi:ℝ):ℂ)^I.card

theorem even_core_density (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (cp : 0 < c₀)
    (rate : goalRate n p < (exp (H/c₀+1) ^ 2)⁻¹) (Y : Rows n p) (q t : ℝ) (s θ x : Vec p)
    (σ : ℝ) :
    evenInnerDensity Y q t s θ x ν I σ c₀ H = coreDensity Y q t s θ x ν I σ H := by
  unfold evenInnerDensity coreDensity
  rw [Set.inter_eq_self_of_subset_right (innerBall_subset_low ne cp rate)]
  simp_rw [even_radial_cosh hv]

/-- One finite sum of spatial and frequency integrals, with the polynomial
noise moments taken under the original multiplier law. -/
def evenCoreMass (Y : Rows n p) (q t : ℝ) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (κ σ R H : ℝ) (z : Vec p) :=
  ∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R,
    (coreDensity Y q t (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
      (extendI I x) ν I σ H).re

end HD44.Six.Counts.SparseRank.Tiles
