import SelfNormalized.Section824RunIndex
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
open SelfNormalized.EmpiricalGram
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {κ ρ b B : ℝ}

def energy (z : Fin d → ℝ) : ℝ := ∑ j, (z j)^2
def projection (f : Fin d → Ω → ℝ) (z : Fin d → ℝ) (x : Ω) := ∑ j,z j * f j x

def spans (f : Fin d → Ω → ℝ) (κ : ℝ) (x : Fin n → Ω) : Prop :=
  ∀ z, (n:ℝ)*κ*energy z ≤ ∑ k, projection f z (x k)^2

/-- The Gram lower bound persists in an iid sample except with
exponentially small probability, on the same bounded component
for all n. This estimate is simultaneous in every direction. -/
theorem feature_spanning (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin d → Ω → ℝ) (ym : ∀ i, Measurable (Y i))
    (height : Ω → ℝ) (hm : Measurable height) (gap : featureGap μ Y b ρ)
    (bp : 0 < b) (ru : ρ < 1) :
    ∃ (S : Set Ω) (B κ c : ℝ), MeasurableSet S ∧ 0 < B ∧ 0 < κ ∧ 0 < c ∧
      μ.real Sᶜ ≤ (1-ρ)/4 ∧ (∀ x ∈ S, |height x| ≤ B) ∧
      (∀ x ∈ S, ∀ i, |Y i x| ≤ B) ∧
      ∀ n : ℕ, (Measure.pi (fun _ : Fin n => μ)).real
        {x | ¬ spans (clipFeature S B Y) κ x} ≤ (d:ℝ)^2 * (2 * exp (-c*n)) := by
  obtain ⟨B,S,Bp,sm,small,hb,yb⟩ := bounded_features μ Y ym height hm ru
  let L := (1-ρ)/(b*B)^2
  have lp : 0 < L := div_pos (by linarith) (by positivity)
  let e := min 1 (L/(2*((d:ℝ)+1)))
  have ep : 0 < e := by unfold e; positivity
  have sz : (d:ℝ)*e ≤ L/2 := by
    have k : e ≤ L/(2*((d:ℝ)+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at k
    linarith only [ep,k]
  refine ⟨S,B,L/2,e^2/16,sm,Bp,by positivity,by positivity,small,hb,yb,?_⟩
  intro n
  have h := inheritance μ n _ (clip_measurable S sm B Y ym) (clip_le_one S Bp Y yb)
    L e ep.le (min_le_left _ _) sz (clip_gram μ Y ym gap bp S sm small Bp yb)
  simp only [spans,not_forall,not_le,projection,energy]
  rw [show -(e^2/16)*(n:ℝ) = -(n:ℝ)*e^2/16 by ring]
  exact h

/-- The precise C₄ assumption of the manuscript yields a jointly
spanning bounded subset of the original sample, including the full
linear and quadratic lifts. There is no independent design sample. -/
theorem raw_lift_reservoir [NeZero p] (P : RowLaw p)
    (gap : liftGap P 4 b ρ) (bp : 0 < b) (ru : ρ < 1) :
    ∃ (S : Set (Fin p → ℝ)) (B κ c : ℝ), MeasurableSet S ∧ 0 < B ∧ 0 < κ ∧ 0 < c ∧
      (P : Measure (Fin p → ℝ)).real Sᶜ ≤ (1-ρ)/4 ∧
      (∀ x ∈ S, ∀ j, |x j| ≤ B) ∧ (∀ x ∈ S, ∀ i, |rawFeature p 4 i x| ≤ B) ∧
      ∀ n : ℕ, (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
        {x | ¬ spans (clipFeature S B (rawFeature p 4)) κ x} ≤
        (liftDim p 4 : ℝ)^2 * (2 * exp (-c*n)) := by
  obtain ⟨S,B,K,c,sm,Bp,kp,cp,small,bnd,yb,prob⟩ := feature_spanning _ _ (rawFeature_meas p 4)
    rawSize (raw_height_meas p) (rawFeature_gap P gap) bp ru
  refine ⟨S,B,K,c,sm,Bp,kp,cp,small,?_,yb,prob⟩
  intro x hx j
  exact (Finset.le_sup' (fun i => |x i|) (Finset.mem_univ j)).trans
    ((le_abs_self _).trans (bnd x hx))

omit [MeasurableSpace Ω] in
theorem projection_le (f : Fin d → Ω → ℝ) (fb : ∀ i x, |f i x| ≤ 1)
    (z : Fin d → ℝ) (x : Ω) : projection f z x ^ 2 ≤ energy z * d := by
  have b : ∑ i, f i x^2 ≤ (d:ℝ) := by
    calc
      _ ≤ ∑ _ : Fin d, (1:ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (fb i x) 2
      _ = _ := by simp
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (fun i => f i x)).trans
    (mul_le_mul_of_nonneg_left b (by positivity))

omit [MeasurableSpace Ω] in
/-- Omission is charged deterministically, so the good sample need
not be chosen again for each subset of omitted rows. -/
theorem after_deletion (f : Fin d → Ω → ℝ) (fb : ∀ i x, |f i x| ≤ 1)
    {x : Fin n → Ω} (good : spans f κ x)
    (D : Finset (Fin n)) (small : (D.card:ℝ)*d ≤ n*κ/2) (z : Fin d → ℝ) :
    (n:ℝ)*κ/2 * energy z ≤ ∑ k ∈ Finset.univ \ D, projection f z (x k)^2 := by
  have lost : ∑ k ∈ D, projection f z (x k)^2 ≤ D.card * (energy z*d) := by
    exact (Finset.sum_le_sum (fun k _ => projection_le f fb z (x k))).trans_eq
      (by rw [Finset.sum_const,nsmul_eq_mul])
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ D)]
  have nn : 0 ≤ energy z := by unfold energy; positivity
  linarith only [good z,lost,mul_le_mul_of_nonneg_right small nn]

end SelfNormalized.TwoRunBounds
end
