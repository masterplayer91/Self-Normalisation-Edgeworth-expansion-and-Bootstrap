import SelfNormalized.Section824RunCap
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
variable {Ω : Type*} {d : ℕ} {B κ b ρ c : ℝ}

def normFreq (n : ℕ) (z : Fin d → ℝ) := fun i => z i / √(n:ℝ)

theorem normFreq_energy (n : ℕ) (z : Fin d → ℝ) :
    energy (normFreq n z) = energy z / n := by
  unfold energy normFreq
  simp only [div_pow,Real.sq_sqrt (Nat.cast_nonneg n),Finset.sum_div]

/-- Combined low- and high-frequency damping of the normalized row
product, using the joint Gram and no frequency-dependent selections. -/
theorem product_from_spans [NeZero n] (S : Set Ω) (Y : Fin d → Ω → ℝ)
    (Bp : 0 < B) (yb : ∀ x ∈ S, ∀ i, |Y i x| ≤ B) {x : Fin n → Ω}
    (good : spans (clipFeature S B Y) κ x) (D : Finset (Fin n))
    (small : (D.card:ℝ)*d ≤ n*κ/2) (cn : 0 ≤ c) (s t : Fin d → ℝ) :
    let a := retained Y x D (normFreq n s)
    let b' := retained Y x D (normFreq n t)
    exp (-c * ∑ k, min 1 (a k ^ 2 + b' k ^ 2)) ≤
      exp (-(c * capFactor d B * κ/2) * min (n:ℝ) (energy s + energy t)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have u := cap_sum S Y Bp yb good D small (normFreq n s) (normFreq n t)
  rw [normFreq_energy, normFreq_energy, ← add_div] at u
  have eq : (n:ℝ) * min 1 ((energy s + energy t)/n) =
      min (n:ℝ) (energy s + energy t) := by
    rw [mul_min_of_nonneg _ _ np.le, mul_one, mul_div_cancel₀ _ np.ne']
  rw [←eq,exp_le_exp]
  exact (mul_le_mul_of_nonpos_left u (neg_nonpos.mpr cn)).trans_eq (by ring)

/-- Polynomial designs with normalized frequencies. In the two-run path
the coefficients s are supported on linear monomials and t on quadratic
ones. This statement allows both vectors to use the entire lift. -/
def runTransform (ν : ProbabilityMeasure ℝ) (Y : Fin d → Ω → ℝ)
    (x : Fin n → Ω) (D : Finset (Fin n)) (s t : Fin d → ℝ) : ℂ :=
  phi (Measure.pi (fun _ : Fin n => (ν : Measure ℝ)))
    (fun w => ∑ k, quadPhase (retained Y x D (normFreq n s) k)
      (retained Y x D (normFreq n t) k) (w k))

/-- One good original-data event, simultaneous for all omissions of at
most four observations. The constants are independent of n. -/
theorem four_omission_design [NeZero p] (P : RowLaw p)
    (gap : liftGap P 4 b ρ) (bp : 0 < b) (ru : ρ < 1) :
    ∃ (S : Set (Fin p → ℝ)) (B κ c : ℝ) (N : ℕ), MeasurableSet S ∧
      0 < B ∧ 0 < κ ∧ 0 < c ∧ (∀ x ∈ S, ∀ j, |x j| ≤ B) ∧
      (∀ x ∈ S, ∀ i, |rawFeature p 4 i x| ≤ B) ∧
      ∀ n : ℕ, N ≤ n →
        (∀ D : Finset (Fin n), D.card ≤ 4 → (D.card:ℝ)*liftDim p 4 ≤ n*κ/2) ∧
        (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
          {x | ¬ spans (clipFeature S B (rawFeature p 4)) κ x} ≤
          (liftDim p 4 : ℝ)^2 * (2 * exp (-c*n)) := by
  obtain ⟨S,B,κ,c,ms,Bp,kp,cp,_,raw,yb,prob⟩ := raw_lift_reservoir P gap bp ru
  let N := ⌈8*(liftDim p 4:ℝ)/κ⌉₊
  refine ⟨S,B,κ,c,N,ms,Bp,kp,cp,raw,yb,?_⟩
  intro n hn
  refine ⟨?_,prob n⟩
  intro D hd
  have le : 8*(liftDim p 4:ℝ)/κ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  rw [div_le_iff₀ kp] at le
  have size : (D.card:ℝ) ≤ 4 := by exact_mod_cast hd
  linarith only [le, mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (liftDim p 4) (α:=ℝ))]

/-- The normalized transform estimate on the two actual experiments.
Even the worst failure over continuums of frequencies and all deletions
has exponentially small outer probability in the original sample. -/
theorem both_runs_transform [NeZero p] (P : RowLaw p)
    (gap : liftGap P 4 b ρ) (bp : 0 < b) (ru : ρ < 1) :
    ∃ (a c : ℝ) (N : ℕ), 0 < a ∧ 0 < c ∧ ∀ n : ℕ, ∀ [NeZero n], N ≤ n →
      (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
        {x | ∃ ν : ProbabilityMeasure ℝ, (ν = runOneLaw ∨ ν = runTwoLaw) ∧
          ∃ D : Finset (Fin n), D.card ≤ 4 ∧ ∃ s t,
            exp (-a * min (n:ℝ) (energy s + energy t)) <
              ‖runTransform ν (rawFeature p 4) x D s t‖} ≤
        (liftDim p 4 : ℝ)^2 * (2 * exp (-c*n)) := by
  obtain ⟨S,B,κ,c,N,_,Bp,kp,cp,_,yb,design⟩ := four_omission_design P gap bp ru
  obtain ⟨u,up,damp⟩ := run_damping_product
  have f := capFactor_pos (liftDim p 4) Bp
  refine ⟨u * capFactor (liftDim p 4) B * κ/2,c,N,by positivity,cp,?_⟩
  intro n inst hn
  obtain ⟨omitSmall,bad⟩ := design n hn
  refine le_trans (measureReal_mono ?_) bad
  rintro x ⟨ν,law,D,small,s,t,fail⟩ good
  exact not_lt_of_ge ((damp ν law _ _).trans
    (product_from_spans S _ Bp yb good D (omitSmall D small) up.le s t)) fail

#print axioms both_runs_transform
#print axioms run_covariance

end SelfNormalized.TwoRunBounds
end
