import HD44.SparseFlags
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}
open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S U : ℝ}
variable {h g : Rows n p → ℝ}

/-- This bound has no global exceptional probability. It remains useful
even when p is much larger than the reciprocal of the target error. -/
theorem one_run (mn : 0 ≤ M) (loc : Location n p q T) (std : standardRows P)
    (r : Regime n p M κ) (g : Mill.design P M Y)
    (hv : ν = W₁ ∨ ν = W₂) (j : Fin p) :
    p * (sample ν n).real {w | q < |component (weighted (trim Y) w) j|} ≤
      millsPrice (wc M T 4) T := by
  have wt : Wild45.Weight ν := by rcases hv with rfl|rfl;exact Wild45.weight1;exact Wild45.weight2
  have bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ 4 := by
    rcases hv with rfl|rfl;exact support1;exact support2
  have z := fitted_array wt (by norm_num : (0:ℝ) < 4) bn loc std g mn r.large r.small j
  have cost := risk z loc.sp (zero_le_one.trans loc.Ap) pdim loc.price (le_refl (0:ℝ))
  rw [Real.exp_zero,mul_one] at cost
  refine (mul_le_mul_of_nonneg_left (real_ae ?_) (Nat.cast_nonneg _)).trans cost
  filter_upwards [support_sample (n:=n) bn] with w hw
  intro high
  apply alarm_plain z (le_refl (0:ℝ))
  have eq (i) : weightedX 4 q Y j i (w i) = amp n q * weighted (trim Y) w i j := by
    unfold weightedX mult weighted;rw [hw];ring
  rw [scaled_score (X:=weightedX 4 q Y j) (x:=w) (z:=weighted (trim Y) w) (j:=j) (ap loc).ne' eq,
    sub_zero,←sq_abs (component _ _)]
  exact pow_lt_pow_left₀ high loc.sp.le (by decide)

theorem single_flag (mn : 0 ≤ M) (eu : η < 1/2) (loc : Location n p q T)
    (std : standardRows P) (r : Regime n p M κ) (lo : lowerChart P n M 4 q η)
    (g : Mill.design P M Y) (hv : ν = W₁ ∨ ν = W₂)
    (price : 2 * millsPrice (wc M T 4) T ≤ A) (an : 0 ≤ A) (t : ℝ) (j : Fin p) :
    (sample ν n).real {w | j ∈ flags (weighted (trim Y) w) q t} ≤ A * gaussTail q := by
  have cl := close_trimmed r.small g mn (by norm_num : (1:ℝ) ≤ 4)
  have sy := r.valid std cl
  have ql : 1/2 ≤ p * gaussTail q := by
    linarith only [Winner.survival sy q,lo _ sy cl,eu]
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  apply le_of_mul_le_mul_left _ pp
  have l := one_run mn loc std r g hv j
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) pp.le).trans (l.trans ?_)
  · intro w hw
    exact (mem_filter.mp hw).2.1
  · linarith only [price,mul_le_mul_of_nonneg_left ql an]

end SparseRank
end Counts
end HD44.Six
