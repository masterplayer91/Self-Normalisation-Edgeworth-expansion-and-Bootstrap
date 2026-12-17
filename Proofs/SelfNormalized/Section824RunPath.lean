import SelfNormalized.Section824RunMixture
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

open SelfNormalized.Specification (liftGap)
variable {Ω : Type*} {d : ℕ} {B κ b ρ c α : ℝ}

def activeFrequency (α : ℝ) (t : Fin d → ℝ) : Fin d → ℝ :=
  if 1/2 ≤ α then t else 0

def pathEnergy (α : ℝ) (s t : Fin d → ℝ) : ℝ :=
  energy s + energy (activeFrequency α t)

theorem pathEnergy_low (h : α < 1/2) (s t : Fin d → ℝ) :
    pathEnergy α s t = energy s := by
  rw [pathEnergy,activeFrequency,if_neg (not_le.mpr h)]
  simp [energy]

theorem pathEnergy_high (h : 1/2 ≤ α) (s t : Fin d → ℝ) :
    pathEnergy α s t = energy s + energy t := by
  rw [pathEnergy,activeFrequency,if_pos h]

theorem active_projection (α : ℝ) (Y : Fin d → Ω → ℝ)
    (x : Fin n → Ω) (D : Finset (Fin n)) (t : Fin d → ℝ) (k : Fin n) :
    activeSlot α (retained Y x D (normFreq n t) k) =
      retained Y x D (normFreq n (activeFrequency α t)) k := by
  by_cases h : 1/2 ≤ α
  · rw [activeSlot,activeFrequency,if_pos h,if_pos h]
  · rw [activeSlot,activeFrequency,if_neg h,if_neg h]
    simp [retained,normFreq,projection]

/-- Characteristic integral on the genuine product of the two-arm
mixture laws. Each observation uses one common scalar across coordinates. -/
def pathTransform (ν : ProbabilityMeasure ℝ) (α : ℝ) (Y : Fin d → Ω → ℝ)
    (x : Fin n → Ω) (D : Finset (Fin n)) (s t : Fin d → ℝ) : ℂ :=
  phi (Measure.pi (fun _ : Fin n => pathMeasure ν α))
    (fun z => ∑ k, pathPhase (retained Y x D (normFreq n s) k)
      (retained Y x D (normFreq n t) k) (z k))

/-- Uniform over the entire path. In the lower half of the path the
quadratic frequency is unrestricted while the exponent is determined
by the numerator frequency alone. -/
theorem path_product_damping :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ProbabilityMeasure ℝ, ν = runOneLaw ∨ ν = runTwoLaw →
      ∀ α ∈ Icc (0:ℝ) 1, ∀ {Ω : Type} {d n : ℕ}
        (Y : Fin d → Ω → ℝ) (x : Fin n → Ω) (D : Finset (Fin n)) (s t : Fin d → ℝ),
        ‖pathTransform ν α Y x D s t‖ ≤
          exp (-c * ∑ k, min 1 (retained Y x D (normFreq n s) k ^ 2 +
            retained Y x D (normFreq n (activeFrequency α t)) k ^ 2)) := by
  obtain ⟨a,ap,damp⟩ := path_row_damping
  refine ⟨a,ap,?_⟩
  intro ν law α ha Ω d n Y x D s t
  letI : IsProbabilityMeasure (pathMeasure ν α) := path_prob ν ha
  unfold pathTransform
  rw [independent_phases _ (fun k => pathPhase (retained Y x D (normFreq n s) k)
    (retained Y x D (normFreq n t) k)), norm_prod, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro k _
  rw [←active_projection]
  exact damp ν law α ha _ _

/-- On a good original design the complete interpolation, both laws and
all allowed omission sets satisfy the same normalized frequency bound. -/
def PathDamping (Y : Fin d → Ω → ℝ) (a : ℝ) (x : Fin n → Ω) : Prop :=
  ∀ ν : ProbabilityMeasure ℝ, ν = runOneLaw ∨ ν = runTwoLaw →
    ∀ α ∈ Icc (0:ℝ) 1, ∀ D : Finset (Fin n), D.card ≤ 4 → ∀ s t : Fin d → ℝ,
      ‖pathTransform ν α Y x D s t‖ ≤ exp (-a * min (n:ℝ) (pathEnergy α s t))

theorem path_damping_design [NeZero p] (P : RowLaw p)
    (gap : liftGap P 4 b ρ) (bp : 0 < b) (ru : ρ < 1) :
    ∃ (a c : ℝ) (N : ℕ), 0 < a ∧ 0 < c ∧ ∀ n : ℕ, ∀ [NeZero n], N ≤ n →
      (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
        {x | ¬ PathDamping (rawFeature p 4) a x} ≤
        (liftDim p 4 : ℝ)^2 * (2 * exp (-c*n)) := by
  obtain ⟨S,B,κ,c,N,_,Bp,kp,cp,_,yb,design⟩ := four_omission_design P gap bp ru
  obtain ⟨u,up,damp⟩ := path_product_damping
  have f := capFactor_pos (liftDim p 4) Bp
  refine ⟨u * capFactor (liftDim p 4) B * κ/2,c,N,by positivity,cp,?_⟩
  intro n inst hn
  obtain ⟨omitSmall,bad⟩ := design n hn
  refine le_trans (measureReal_mono ?_) bad
  intro x fail good
  apply fail
  intro ν law α ha D small s t
  exact (damp ν law α ha _ _ _ _ _).trans
    (product_from_spans S _ Bp yb good D (omitSmall D small) up.le s (activeFrequency α t))

#print axioms path_damping_design

end SelfNormalized.TwoRunBounds
end
