import HD44.BandIntegral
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

open Counts.SparseRank (blurWidth blockExponent)
variable {σ : ℝ}

def mgfCost (U L C : ℝ) := 16*((U+1)*L) + C*(L+1)*51^3

theorem face_envelope (hv : ν = W₁ ∨ ν = W₂) (reg : Regular P M Y)
    (law : spectralBounds P κ U) (cn : 0 < C) (ln : 0 ≤ L) (un : 0 ≤ U)
    (size : (I.card:ℝ) ≤ Dsize n p) (ss : ∀ j, |s j| = 1) (ht : On θ I)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (l : Labels ι p) (ca : ∀ j, ∑ i, |a j i| ≤ C) (d : Vec p) (y : ℝ) :
    ‖faceWave Y l a s θ d y ν‖ ≤ exp (mgfCost U L C*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨hw⟩ : Nonempty (Weight ν) := by
    rcases hv with rfl|rfl
    · exact ⟨Wild45.weight1⟩
    · exact ⟨Wild45.weight2⟩
  let α := frequency Y (signDir s θ) 1
  let u := frequency Y (signDir s d) y
  let r := contract a θ 1 (√(Dsize n p))
  let t := contract a d y (√(Dsize n p))
  have e : tiltEnergy α ≤ (U+1)*(L*((I.card:ℝ)*Dsize n p)) := by
    refine (freq_energy reg law (sign_on s ht) size).trans ?_
    rw [sign_norm ss]
    exact mul_le_mul_of_nonneg_left tp (by positivity)
  have dx := size_lb (n:=n) (p:=p)
  have xp := Real.sqrt_pos.mpr (zero_lt_one.trans_le dx)
  have h := (contract_le ca zero_le_one xp θ).trans
    (mul_le_mul_of_nonneg_left (l1_tilt ht tp ln) (by positivity))
  have h' : (∑ i,|r i|) ≤ C*(L+1)*(I.card*Dsize n p) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Nat.cast_nonneg _) dx) (by positivity))
    apply le_of_mul_le_mul_right _ xp
    exact h.trans_eq (by ring)
  have rz : ‖∫ w, restricted Y l 51 r t u w ∂rows ν hw α‖ ≤ withinCost 51 r := by
    refine (norm_integral_le_of_norm_le (integrable_const (withinCost 51 r))
      (Eventually.of_forall (restricted_bound (by norm_num) Y l r t u))).trans_eq ?_
    simp
  rw [face_identity,tilt_identity hw hv]
  refine (mul_le_mul (bound_Z hw hv α) rz (norm_nonneg _) (exp_pos _).le).trans ?_
  unfold withinCost
  rw [←exp_add,exp_le_exp]
  unfold mgfCost
  unfold tiltEnergy at e
  linarith only [e,h']

theorem transform_envelope (hv : ν = W₁ ∨ ν = W₂) (reg : Regular P M Y)
    (law : spectralBounds P κ U) (cn : 0 < C) (ln : 0 ≤ L) (un : 0 ≤ U)
    (size : (I.card:ℝ) ≤ Dsize n p) (ss : ∀ j, |s j| = 1) (ht : On θ I)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (l : Labels ι p) (ca : ∀ j, ∑ i, |a j i| ≤ C) (v : I → ℝ) :
    ‖blockTransform Y l a s θ ν I v‖ ≤ exp (mgfCost U L C*((I.card:ℝ)*Dsize n p)) := by
  simpa only [faceWave,one_mul] using
    face_envelope hv reg law cn ln un size ss ht tp l ca (extendI I v) 1

end Cubic
end Uniform
end HD44.Six
