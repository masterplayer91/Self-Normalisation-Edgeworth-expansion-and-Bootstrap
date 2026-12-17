import HD44.FaceTarget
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

set_option linter.unusedSectionVars false

set_option linter.unusedSectionVars false

open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Finset (Fin p)} {e : Fin p → ℝ} {φ : Sheet p}

open Correction
variable {ξ : Vec n} {j : Fin p} {U : Correction.Faces n p}

/-- Centering in the fitted problem is at the conditional expectation.
This is the quadratic empirical increment, in scaled units. -/
def noiseSlot (Y : Rows n p) (ξ : Vec n) (j k : Fin p) :=
  mu n p ^ 2 * (gram (weighted (trim Y) ξ) j k - gram (trim Y) j k)

theorem noise_core (Y : Rows n p) (hz : calm Y M 4 ξ) (j k : Fin p) :
    mu n p^2 * |gram (weighted (tiny Y) ξ) j k - gram (tiny Y) j k| ≤
      17 * (coeffM M+2) * eps n p := by
  have id : mu n p * (gram (weighted (tiny Y) ξ) j k - gram (tiny Y) j k) =
      fluctuations (rowcoef Y (mu n p) j k) ξ := by
    unfold gram fluctuations rowcoef HD44.Six.pair weighted tiny
    rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl; intros;ring
  have t := mul_le_mul_of_nonneg_left (hz j k) (mu_pos (n:=n) (p:=p)).le
  rw [←id,abs_mul,abs_of_pos mu_pos,boundNoise,coreBound,← mu_sq] at t
  unfold coeffM eps
  linarith only [t]

theorem noise_tail_slots (rs : goalRate n p < 1) (Y : Rows n p)
    (hw : ∀ i, |ξ i| ≤ 4) (j k : Fin p) :
    mu n p^2 * |(gram (weighted (trim Y) ξ) j k - gram (trim Y) j k) -
      (gram (weighted (tiny Y) ξ) j k - gram (tiny Y) j k)| ≤
      17 * (bigSquares Y j+bigSquares Y k) := by
  have row (i : Fin n) :
      |(weighted (trim Y) ξ i j * weighted (trim Y) ξ i k - trim Y i j * trim Y i k) -
       (weighted (tiny Y) ξ i j * weighted (tiny Y) ξ i k - tiny Y i j * tiny Y i k)| ≤
      17 * (extraSq (Hcore n p) (HD44.Six.cutoff n p) (Y i j) +
            extraSq (Hcore n p) (HD44.Six.cutoff n p) (Y i k)) := by
    have c : |ξ i^2 - 1| ≤ 17 := by
      have t := pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
      rw [sq_abs] at t
      apply abs_le.mpr;constructor <;> nlinarith [sq_nonneg (ξ i)]
    have r := mul_le_mul c (one_extra (core_le_cut rs) (Y i j) (Y i k))
      (abs_nonneg _) (by norm_num)
    rw [←abs_mul] at r
    unfold weighted trim tiny
    convert r using 2
    ring
  have z := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun i _ => row i)
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_add_distrib] at z
  rw [←extra_id,←extra_id,←mul_add,mul_left_comm (17:ℝ)]
  exact mul_le_mul_of_nonneg_left z (sq_nonneg _)

theorem noise_slot_bound (reg : Regular P M Y) (hw : ∀ i, |ξ i| ≤ 4)
    (hz : calm Y M 4 ξ) (j k : Fin p) :
    |noiseSlot Y ξ j k / 34| ≤ Correction.radius M Y j + Correction.radius M Y k := by
  rw [abs_div,div_le_iff₀ (by norm_num : 0 < |(34:ℝ)|),noiseSlot,abs_mul,
    abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<34)]
  have t := mul_le_mul_of_nonneg_left (abs_sub_le
    (gram (weighted (trim Y) ξ) j k - gram (trim Y) j k)
    (gram (weighted (tiny Y) ξ) j k - gram (tiny Y) j k) 0) (sq_nonneg (mu n p))
  simp only [sub_zero,mul_add] at t
  unfold Correction.radius
  linarith only [t,noise_tail_slots reg.rs Y hw j k,noise_core Y hz j k,
    mul_le_mul_of_nonneg_right (cm reg.mn) (eps_pos (n:=n) (p:=p)).le,
    eps_pos (n:=n) (p:=p),big_nn Y j,big_nn Y k]

end SparseRank
end Counts
end HD44.Six
