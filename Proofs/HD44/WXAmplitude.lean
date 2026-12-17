import HD44.WXAmplitudeDef
import HD44.WBaseSumEnergy
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (On extendI selectSigns signDir prefactor frequency)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {κ : ℝ} {s θ : Vec p} {u : I → Bool} {x : I → ℝ}

theorem amp_freq (Y : Rows n p) (I : Finset (Fin p)) (s : Vec p)
    (v : I → ℝ) (l : Fin n) :
    Uniform.Cubic.frequency Y (signDir s (extendI I v)) 1 l =
      ∑ j : I, (s j * trim Y l j / √(n:ℝ)) * v j := by
  rw [Uniform.Cubic.frequency,Uniform.Cubic.project,
    Gauss.restrict I _ (fun i hi => by simp [signDir,extendI,hi]),mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [signDir,extendI,j.property,dif_pos]
  ring

theorem amp_cross (th : Through Y I s θ (extendI I x)) (v : I → ℝ) :
    (∑ l, Uniform.Cubic.frequency Y (signDir s θ) 1 l *
      Uniform.Cubic.frequency Y (signDir s (extendI I v)) 1 l) =
      ∑ i,extendI I v i*extendI I x i := by
  have hd : On (extendI I v) I := fun i hi => by simp [extendI,hi]
  rw [← BaseSum.paired hd th]
  have z (a b : ℝ) : (1 / √(n:ℝ) * a) * (1 / √(n:ℝ) * b) = (a*b) / (n:ℝ) := by
    rw [mul_mul_mul_comm,←sq,div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  simp only [Uniform.Cubic.frequency,z,← Finset.sum_div,BaseSum.mixed]
  congr 1
  simp only [Uniform.Cubic.project,gram,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  exact sum_congr rfl fun _ _ => by ring

theorem amp_squares (ht : On θ I) (th : Through Y I s θ (extendI I x)) (v : I → ℝ) :
    (∑ l, amp Y I s θ v l ^ 2 / 2) =
      (((∑ j,θ j * extendI I x j)/2 : ℝ) : ℂ) -
      (((∑ l,(∑ j : I, (s j * trim Y l j / √(n:ℝ)) * v j)^2)/2 : ℝ) : ℂ) +
      ((∑ j,extendI I v j * extendI I x j : ℝ) : ℂ) * Complex.I := by
  have sq (a b : ℝ) : Uniform.Cubic.pair a b ^ 2 / 2 =
      ((a^2/2 : ℝ) : ℂ) - ((b^2/2 : ℝ) : ℂ) + ((a*b:ℝ) : ℂ)*Complex.I := by
    simp [Uniform.Cubic.pair,pow_two,Complex.ext_iff]
    constructor <;> ring
  have eq : (∑ l, Uniform.Cubic.frequency Y (signDir s θ) 1 l ^ 2) =
      ∑ j,θ j * extendI I x j :=
    (MarkLF.freq_quad Y _).trans (energy_at ht th)
  simp only [amp,sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←Complex.ofReal_sum,
    ←Finset.sum_div,eq,amp_cross th v]
  simp only [amp_freq]

/-- The oscillatory contribution from the covariance cancels the Fourier
phase of the spatial prefactor. No integration is needed for this identity. -/
theorem amp_gaussian_raw (ht : On θ I) (th : Through Y I s θ (extendI I x)) (v : I → ℝ) :
    prefactor I θ (extendI I x) 0 v * Complex.exp (∑ l, amp Y I s θ v l ^ 2 / 2) =
      (exp (-(∑ j,θ j * extendI I x j)/2) : ℂ) *
      (exp (-(∑ l,(∑ j : I, (s j * trim Y l j / √(n:ℝ)) * v j)^2)/2) : ℂ) := by
  rw [amp_squares ht th,prefactor,Uniform.Cubic.pair,←Complex.exp_add,
    Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem amp_gaussian
    (ht : On (canonicalTilt Y I (selectSigns I u) κ x) I)
    (th : Through Y I (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x) (extendI I x))
    (v : I → ℝ) :
    prefactor I (canonicalTilt Y I (selectSigns I u) κ x) (extendI I x) 0 v *
      Complex.exp (∑ l, amp Y I (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x) v l ^ 2 / 2) =
      (gaussEnvelope Y I κ u x : ℂ) * (exp (-(∑ l,(∑ j : I,
        (selectSigns I u j * trim Y l j / √(n:ℝ)) * v j)^2)/2) : ℂ) :=
  amp_gaussian_raw ht th v

theorem amp_gaussian_div
    (ht : On (canonicalTilt Y I (selectSigns I u) κ x) I)
    (th : Through Y I (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x) (extendI I x))
    (v : I → ℝ) :
    prefactor I (canonicalTilt Y I (selectSigns I u) κ x) (extendI I x) 0 v *
      Complex.exp ((∑ l,amp Y I (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x) v l ^ 2)/2) =
      (gaussEnvelope Y I κ u x : ℂ) * (exp (-(∑ l,(∑ j : I,
        (selectSigns I u j * trim Y l j / √(n:ℝ)) * v j)^2)/2) : ℂ) := by
  rw [Finset.sum_div]
  exact amp_gaussian ht th v

end HD44.Six.Counts.SparseRank.Tiles
