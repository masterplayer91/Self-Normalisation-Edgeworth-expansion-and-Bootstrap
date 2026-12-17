import SelfNormalized.Section832Coeff
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
open Finset MeasureTheory
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {w f e : Finset ι → ℝ} {S T : Finset ι}
set_option maxHeartbeats 1000000

variable {u : ℕ → ℝ} {d : ι → ℝ} {G : Finset ι → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω]

def patterns (μ : Measure Ω) (X : Ω → Finset ι) (J : Finset ι) :=
  μ.real (X ⁻¹' {J})

theorem patterns_joint (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → Finset ι)
    (xm : ∀ B, MeasurableSet (X ⁻¹' {B})) (J : Finset ι) :
    joint (patterns μ X) J = μ.real {x | J ⊆ X x} := by
  classical
  unfold joint patterns
  simp only [mul_ite, mul_one, mul_zero, ←sum_filter]
  rw [sum_measureReal_preimage_singleton _ (fun b _ => xm b)]
  congr 1; ext x; simp

theorem patterns_avoid (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → Finset ι)
    (xm : ∀ B, MeasurableSet (X ⁻¹' {B})) (S : Finset ι) :
    avoid (patterns μ X) S = μ.real {x | (S ∩ X x).card = 0} := by
  classical
  unfold avoid patterns
  simp only [mul_ite, mul_one, mul_zero, ←sum_filter]
  rw [sum_measureReal_preimage_singleton _ (fun b _ => xm b)]
  congr 1; ext x; simp

/-- Distributional form for any law of the full vector of multipliers.
The pattern need not have independent coordinates. -/
theorem law_bound (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → Finset ι)
    (xm : ∀ B, MeasurableSet (X ⁻¹' {B})) (hu : Monotone u) (un : ∀ k, 0 ≤ u k)
    (dn : ∀ j, 0 ≤ d j) (hw : ∀ J, 0 ≤ w J) {a : ℝ} (an : 0 ≤ a)
    (gf : ∀ J ⊆ S, |f J| ≤ cover w a J)
    (one : ∀ J ⊆ S, J.card=1 → ¬admissible u d J → μ.real {x | J ⊆ X x} ≤ cover w a J)
    (m : ℕ) (mp : 1 ≤ m)
    (test : ∀ J ⊆ S, J.card≤m → admissible u d J →
      |μ.real {x | J ⊆ X x} - f J| ≤ toll u d (cover w a) J) :
    |μ.real {x | (S ∩ X x).card=0} - partialSum f S m| ≤
      (1/2:ℝ)^m * generating w (2*a) + 8 * ∑ j, coeff u (cover w a) j * d j := by
  rw [← patterns_avoid μ X xm]
  have h : ∀ J, 0 ≤ patterns μ X J := fun _ => measureReal_nonneg
  refine le_trans (marked h hu un dn (cover_nn hw an) gf ?_ m mp ?_) ?_
  · intro J js sz bad
    rw [patterns_joint μ X xm];exact one J js sz bad
  · intro J js sz ok
    rw [patterns_joint μ X xm]; exact test J js sz ok
  · exact add_le_add (layer_cover hw an S m)
      (mul_le_mul_of_nonneg_left (all_tolls un dn (cover_nn hw an) S m) (by norm_num))
#print axioms law_bound

end OrdinaryWildThreeHalves.AdaptiveSieve
