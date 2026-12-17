import HD44.WYSymbolPrice
import HD44.WYScaleAmp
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

open Uniform.Cubic (select_abs)
open Tilt.Jet
variable {D h : ℝ} {a : Fin n → ℂ} {w : Vec n}

/-- Every coefficient of the fitted covariance expansion has polynomial
growth of degree at most six on the full spatial and Fourier domain. -/
theorem symbol_growth (reg : Correction.Regular P M Y) (ne : I.Nonempty)
    (hv : ν = W₁ ∨ ν = W₂) (u : I → Bool) (x v : I → ℝ)
    (j : ι → Coord p) (hj : Fintype.card ι < 4) :
    ‖symbolValue (Wild45.raw ν 4:ℂ)
      (amp Y I (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x) v)
      (markList Y j)‖ ≤ symbolPrice M κ ^ I.card * (1+len I x+len I v)^6 := by
  let s := selectSigns I u
  let h := jointScale I x v
  have hp : 0 < h := jointScale_pos I x v
  have hh : 1 ≤ h := jointScale_one I x v
  obtain ⟨xm,vm⟩ := jointScale_mem n ne x v
  obtain ⟨ht,en⟩ := tilt_control Y I s κ (h⁻¹ • x)
  have ln : 0 ≤ spatialScale κ 1 := by unfold spatialScale; positivity
  obtain ⟨w,wp,ax,vy,_,_,su⟩ := row_envelope reg ne ln zero_le_one ht
    (en.trans (ball_room κ xm)) (select_abs I u) vm j hj (uniformWeights p)
  refine symbol_cauchy_bound (markList Y j) hv (rowPrice_one M (spatialScale κ 1) 1)
    ne.card_pos (w:=fun i => h*w i) (fun i => mul_pos hp (wp i)) ?_ ?_ hh ?_
  · intro i
    rw [amp_scale Y I (selectSigns I u) κ x v i,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hp,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ax i) hp.le
  · intro z hz i
    exact (vy z hz i).trans (pow_le_pow_left₀ (wp i).le (le_mul_of_one_le_left (wp i).le hh) 2)
  · simp only [mul_pow,←mul_sum]
    exact mul_le_mul_of_nonneg_left su (by positivity)

end HD44.Six.Counts.SparseRank.Tiles
