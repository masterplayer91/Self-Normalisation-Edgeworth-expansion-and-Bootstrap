import HD44.FaceContraction
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

open Counts.SparseRank (fitLinear)
variable {G c₀ H₁ U : ℝ} {θ s : Vec p} {l : Labels ι p} {a : Fin p → ι → ℝ}

/-- Signed selected numerator minus the polynomial part of the threshold.
The sign is applied to the numerator only. -/
def faceScore (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s : Vec p) (w : Vec n) (j : Fin p) :=
  s j * fitLinear Y j w - poly (a j) (realized Y l w) / √(Dsize n p)

def faceWave (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ d : Vec p) (y : ℝ) (ν : ProbabilityMeasure ℝ) :=
  ∫ w in chart Y l 51, Complex.exp (pair
    (∑ j,θ j * faceScore Y l a s w j)
    (y*(∑ j,d j * faceScore Y l a s w j))) ∂sample ν n

theorem contracted_score (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s d : Vec p) (y : ℝ) (w : Vec n) :
    y*(∑ j,d j * faceScore Y l a s w j) =
    (∑ i,frequency Y (signDir s d) y i*w i) +
      poly (contract a d y (√(Dsize n p))) (realized Y l w) := by
  rw [linear_score,poly_contract]
  simp only [faceScore,mul_sub,sum_sub_distrib,←mul_div_assoc,←Finset.sum_div]
  ring

theorem face_identity (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ d : Vec p) (y : ℝ) (ν : ProbabilityMeasure ℝ) :
    faceWave Y l a s θ d y ν =
    fourier Y l (contract a θ 1 (√(Dsize n p))) (contract a d y (√(Dsize n p)))
      (frequency Y (signDir s d) y) (frequency Y (signDir s θ) 1) ν := by
  unfold faceWave fourier
  rw [← integral_indicator (chart_meas Y l 51)]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ chart Y l 51
  · simp only [restricted,Set.indicator_of_mem hw,signal]
    rw [contracted_score Y l a s d y w,show (∑ j,θ j*faceScore Y l a s w j) =
      (∑ i,frequency Y (signDir s θ) 1 i*w i)+
      poly (contract a θ 1 (√(Dsize n p))) (realized Y l w) by
        simpa only [one_mul] using contracted_score Y l a s θ 1 w]
    rw [Complex.real_smul,Complex.ofReal_exp,←Complex.exp_add]
    simp only [pair,Complex.ofReal_add,add_assoc]
  · simp [restricted,hw]

theorem l1_dir (hd : On d I) (unit : ∑ j,d j^2 = 1) :
    (∑ j, |d j|) ≤ √(I.card:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [unit,mul_one] using dir_l1_general hd

theorem l1_tilt (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    :
    (∑ j,|θ j|) ≤ (L+1)*I.card*√(Dsize n p) := by
  have dx := size_lb (n:=n) (p:=p)
  have h : (∑ j,|θ j|)^2 ≤ ((L+1)*I.card*√(Dsize n p))^2 := by
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans dx),mul_pow]
    refine (dir_l1_general ht).trans ((mul_le_mul_of_nonneg_left tp (by positivity)).trans ?_)
    have l : L ≤ (L+1)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right l (show 0 ≤ (I.card:ℝ)^2*Dsize n p by
      exact mul_nonneg (sq_nonneg _) (zero_le_one.trans dx))]
  exact le_of_sq_le_sq h (by positivity)

end Cubic
end Uniform
end HD44.Six
