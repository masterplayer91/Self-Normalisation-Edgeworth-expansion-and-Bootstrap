import HD44.WParityBase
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

/-- The even transform of the linear multiplier against a marked word.
The law is still the actual product law, with all slots on the same sample. -/
def evenNoise (Y : Rows n p) (θ d : Vec p) (j : ι → Coord p) (w : Vec n) :=
  Complex.cosh (Uniform.Cubic.pair
    (∑ m,θ m*fitLinear Y m w) (∑ m,d m*fitLinear Y m w)) *
    ∏ r,(noiseSlot Y w (j r).1 (j r).2:ℂ)

theorem evenNoise_eq (Y : Rows n p) (θ d : Vec p) (j : ι → Coord p) (w : Vec n) :
    evenNoise Y θ d j w =
      (MarkLF.noiseBlock Y θ d 1 j w + MarkLF.noiseBlock Y (-θ) (-d) 1 j w)/2 := by
  have negpair (u v : ℝ) : Uniform.Cubic.pair (-u) (-v) = -Uniform.Cubic.pair u v := by
    simp only [Uniform.Cubic.pair,Complex.ofReal_neg,neg_mul,neg_add]
  simp only [evenNoise,Complex.cosh,MarkLF.noiseBlock,one_mul,Pi.neg_apply,neg_mul,
    sum_neg_distrib,negpair]
  ring

theorem evenNoise_integral (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p) (θ d : Vec p)
    (j : ι → Coord p) :
    (∫ w,evenNoise Y θ d j w ∂sample ν n) =
    ((∫ w,MarkLF.noiseBlock Y θ d 1 j w ∂sample ν n) +
      (∫ w,MarkLF.noiseBlock Y (-θ) (-d) 1 j w ∂sample ν n))/2 := by
  simp_rw [evenNoise_eq]
  rw [integral_div,integral_add (MarkLF.noise_integrable hv Y θ d 1 j)
    (MarkLF.noise_integrable hv Y (-θ) (-d) 1 j)]

variable {deg : ι → ℕ}

def coreWord (Y : Rows n p) (θ d : Vec p) (ν : ProbabilityMeasure ℝ)
    (z : ι → ℂ) (j : ∀ i, Fin (deg i) → Coord p) (l : ℕ) (f : Fin l → ι) : ℂ :=
  if Fintype.card (MarkLF.wordSlots deg f) < 4 then
    (∏ i,z (f i)) * ∫ w,evenNoise Y θ d (MarkLF.place j f) w ∂sample ν n
  else 0

def coreSum (Y : Rows n p) (θ d : Vec p) (ν : ProbabilityMeasure ℝ)
    (z : ι → ℂ) (j : ∀ i, Fin (deg i) → Coord p) : ℂ :=
  ∑ l ∈ range 4, (∑ f,coreWord Y θ d ν z j l f)/(l.factorial:ℂ)

theorem coreSum_eq (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p) (θ d : Vec p)
    (z : ι → ℂ) (j : ∀ i, Fin (deg i) → Coord p) :
    coreSum Y θ d ν z j =
      (MarkLF.lowerTaylor Y θ d 1 ν z j + MarkLF.lowerTaylor Y (-θ) (-d) 1 ν z j)/2 := by
  unfold coreSum MarkLF.lowerTaylor
  rw [← sum_add_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro l _
  rw [← add_div,div_right_comm,← sum_add_distrib]
  congr 1
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro f _
  unfold coreWord MarkLF.lowerWord
  split_ifs
  · rw [evenNoise_integral hv]
    ring
  · simp

end HD44.Six.Counts.SparseRank.Tiles
